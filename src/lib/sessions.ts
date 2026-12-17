// Session types (chapter 27): a small language of processes that talk over channels, its checker and
// an interpreter.
//
// A channel has two ends, created together by `new (a, b) : S`: `a` follows the protocol S and `b`
// its dual, where every send becomes a receive and every choice made becomes a choice offered. Each
// end is a linear resource (chapter 23): the checker tracks the protocol left on each end after each
// statement (flow-sensitive, like chapter 24's borrow checker), every step must be the one the
// protocol says, an end can't be used after it's closed or given away, and every end must be closed
// or given away by the end of the procedure.
//
// Types can be recursive through their names (`type Sum = &{next: ?Int. Sum, stop: !Int. end}`), so
// equality of protocols is checked coinductively, as for chapter 14's equi-recursive types.
//
// Session types rule out protocol errors, not deadlocks. In tree mode, the checker also asks for
// the condition of Wadler's CP (linear logic's cut): no process holds both ends of a channel, and a
// spawned process shares at most one channel with the process that spawned it. Then the processes
// and channels always form a tree, and a tree of processes can't wait on each other in a circle.

// ---------- syntax ----------

export type DataType = 'Int' | 'Bool';

export type SType =
  | { t: 'send'; data: DataType; cont: SType }
  | { t: 'recv'; data: DataType; cont: SType }
  | { t: 'select'; branches: [string, SType][] }
  | { t: 'offer'; branches: [string, SType][] }
  | { t: 'end' }
  | { t: 'name'; name: string }
  | { t: 'dual'; of: SType };

export type PType = { t: 'data'; data: DataType } | { t: 'session'; s: SType };

export type Expr =
  | { e: 'int'; value: number }
  | { e: 'bool'; value: boolean }
  | { e: 'var'; name: string }
  | { e: 'un'; op: '-' | '!'; arg: Expr }
  | { e: 'bin'; op: string; left: Expr; right: Expr };

interface Pos { line: number; text: string }

export type Stmt = Pos & (
  | { s: 'send'; chan: string; value: Expr }
  | { s: 'recv'; name: string; chan: string }
  | { s: 'select'; chan: string; label: string }
  | { s: 'offer'; chan: string; branches: { label: string; line: number; body: Stmt[] }[]; endLine: number }
  | { s: 'close'; chan: string }
  | { s: 'new'; a: string; b: string; type: SType }
  | { s: 'call'; spawn: boolean; proc: string; args: Expr[] }
  | { s: 'assign'; name: string; value: Expr }
  | { s: 'print'; value: Expr }
  | { s: 'if'; cond: Expr; then: Stmt[]; else: Stmt[]; elseLine: number | null; endLine: number });

export interface Param { name: string; type: PType }
export interface Proc { name: string; params: Param[]; body: Stmt[]; line: number; endLine: number }
export interface TypeDef { name: string; type: SType; line: number }
export interface SProgram { types: TypeDef[]; procs: Proc[] }

// ---------- printing ----------

const BIN_PREC: Record<string, number> = { '||': 1, '&&': 2, '==': 3, '!=': 3, '<': 4, '<=': 4, '>': 4, '>=': 4, '+': 5, '-': 5, '*': 6 };

export function printExpr(x: Expr, prec = 0): string {
  switch (x.e) {
    case 'int': return String(x.value);
    case 'bool': return String(x.value);
    case 'var': return x.name;
    case 'un': return x.op + printExpr(x.arg, 7);
    case 'bin': {
      const p = BIN_PREC[x.op];
      const s = `${printExpr(x.left, p)} ${x.op} ${printExpr(x.right, p + 1)}`;
      return p < prec ? `(${s})` : s;
    }
  }
}

/** A session type as written: `!Int. ?Bool. end`, `+{ok: end, no: end}`, `dual Calc`. */
export function printSType(T: SType): string {
  switch (T.t) {
    case 'send': return `!${T.data}. ${printSType(T.cont)}`;
    case 'recv': return `?${T.data}. ${printSType(T.cont)}`;
    case 'select': return `+{${T.branches.map(([l, S]) => `${l}: ${printSType(S)}`).join(', ')}}`;
    case 'offer': return `&{${T.branches.map(([l, S]) => `${l}: ${printSType(S)}`).join(', ')}}`;
    case 'end': return 'end';
    case 'name': return T.name;
    case 'dual': return T.of.t === 'name' ? `dual ${T.of.name}` : `dual (${printSType(T.of)})`;
  }
}

export const printPType = (T: PType) => (T.t === 'data' ? T.data : printSType(T.s));

/**
 * The same protocol written in linear logic (chapter 23): sending is ⊗, receiving ⅋, making a
 * choice ⊕ and offering one &, and the end is 1 (the side that closes) or ⊥.
 */
export function printLinear(T: SType): string {
  const go = (T: SType, top: boolean): string => {
    const wrap = (s: string) => (top ? s : `(${s})`);
    switch (T.t) {
      // A chain of one connective reads to the right without parentheses; a change of connective gets them.
      case 'send': return wrap(`${T.data} ⊗ ${go(T.cont, T.cont.t === 'send' || T.cont.t === 'end')}`);
      case 'recv': return wrap(`${T.data} ⅋ ${go(T.cont, T.cont.t === 'recv' || T.cont.t === 'end')}`);
      case 'select': return T.branches.length === 1 ? go(T.branches[0][1], top) : wrap(T.branches.map(([, S]) => go(S, false)).join(' ⊕ '));
      case 'offer': return T.branches.length === 1 ? go(T.branches[0][1], top) : wrap(T.branches.map(([, S]) => go(S, false)).join(' & '));
      case 'end': return '1';
      case 'name': return T.name;
      case 'dual': return `${go(T.of, false)}⊥`;
    }
  };
  return go(T, true);
}

// ---------- lexer and parser ----------

export const SESSION_KEYWORDS = new Set(['type', 'proc', 'send', 'recv', 'select', 'offer', 'close', 'new', 'spawn', 'print', 'if', 'else', 'true', 'false', 'end', 'dual', 'Int', 'Bool']);

export class SessParseError extends Error {
  constructor(message: string, public line: number) { super(message); }
}

interface Tok { kind: 'id' | 'num' | 'sym' | 'eof'; text: string; line: number }

const SYMS = [':=', '=>', '==', '!=', '<=', '>=', '&&', '||', '{', '}', '(', ')', ',', ';', ':', '.', '!', '?', '+', '&', '-', '*', '<', '>', '='];

function lex(src: string): Tok[] {
  const toks: Tok[] = [];
  let i = 0, line = 1;
  while (i < src.length) {
    const c = src[i];
    if (c === '\n') { line++; i++; continue; }
    if (/\s/.test(c)) { i++; continue; }
    if (src.startsWith('//', i)) { while (i < src.length && src[i] !== '\n') i++; continue; }
    const id = /^[A-Za-z_][A-Za-z0-9_']*/.exec(src.slice(i, i + 64));
    if (id) { toks.push({ kind: 'id', text: id[0], line }); i += id[0].length; continue; }
    const num = /^[0-9]+/.exec(src.slice(i, i + 32));
    if (num) { toks.push({ kind: 'num', text: num[0], line }); i += num[0].length; continue; }
    const sym = SYMS.find((s) => src.startsWith(s, i));
    if (sym) { toks.push({ kind: 'sym', text: sym, line }); i += sym.length; continue; }
    throw new SessParseError(`unexpected character ${c}`, line);
  }
  toks.push({ kind: 'eof', text: '', line });
  return toks;
}

const describeTok = (t: Tok) => (t.kind === 'eof' ? 'the end of the program' : `“${t.text}”`);

class Parser {
  private i = 0;
  constructor(private toks: Tok[], private lines: string[]) {}

  private get tok() { return this.toks[this.i]; }
  private next() { return this.toks[this.i++]; }
  private is(text: string) { const t = this.tok; return (t.kind === 'sym' || t.kind === 'id') && t.text === text; }
  private eat(text: string) { if (this.is(text)) { this.i++; return true; } return false; }
  private expect(text: string, what = `“${text}”`) {
    if (!this.eat(text)) throw new SessParseError(`expected ${what}, found ${describeTok(this.tok)}`, this.tok.line);
  }
  private ident(what = 'a name'): string {
    const t = this.tok;
    if (t.kind !== 'id' || SESSION_KEYWORDS.has(t.text)) throw new SessParseError(`expected ${what}, found ${describeTok(t)}`, t.line);
    this.i++;
    return t.text;
  }
  private text(line: number) { return (this.lines[line - 1] ?? '').trim().replace(/\s*\/\/.*$/, ''); }

  program(): SProgram {
    const types: TypeDef[] = [], procs: Proc[] = [];
    while (this.tok.kind !== 'eof') {
      if (this.is('type')) {
        const line = this.next().line;
        const name = this.ident('a type name');
        if (name === 'Int' || name === 'Bool') throw new SessParseError(`${name} is a data type`, line);
        this.expect('=');
        const type = this.stype();
        this.expect(';');
        types.push({ name, type, line });
      } else if (this.is('proc')) {
        procs.push(this.proc());
      } else throw new SessParseError(`expected “type” or “proc”, found ${describeTok(this.tok)}`, this.tok.line);
    }
    return { types, procs };
  }

  private proc(): Proc {
    const line = this.next().line;
    const name = this.ident('a procedure name');
    this.expect('(');
    const params: Param[] = [];
    if (!this.is(')')) {
      do {
        const p = this.ident('a parameter');
        this.expect(':');
        params.push({ name: p, type: this.ptype() });
      } while (this.eat(','));
    }
    this.expect(')');
    const { body, endLine } = this.block();
    return { name, params, body, line, endLine };
  }

  private ptype(): PType {
    if (this.is('Int') || this.is('Bool')) return { t: 'data', data: this.next().text as DataType };
    return { t: 'session', s: this.stype() };
  }

  private dataType(): DataType {
    if (this.is('Int') || this.is('Bool')) return this.next().text as DataType;
    throw new SessParseError(`expected Int or Bool (a message is a number or a boolean), found ${describeTok(this.tok)}`, this.tok.line);
  }

  stype(): SType {
    const t = this.tok;
    if (this.eat('!') || this.eat('?')) {
      const data = this.dataType();
      this.expect('.', '“.” after the type of the message');
      const cont = this.stype();
      return { t: t.text === '!' ? 'send' : 'recv', data, cont };
    }
    if (this.is('+') || this.is('&')) {
      this.next();
      this.expect('{');
      const branches: [string, SType][] = [];
      do {
        const l = this.ident('a label');
        if (branches.some(([m]) => m === l)) throw new SessParseError(`the label ${l} appears twice`, this.tok.line);
        this.expect(':');
        branches.push([l, this.stype()]);
      } while (this.eat(','));
      this.expect('}');
      return { t: t.text === '+' ? 'select' : 'offer', branches };
    }
    if (this.eat('end')) return { t: 'end' };
    if (this.eat('dual')) return { t: 'dual', of: this.atomType() };
    if (this.eat('(')) { const s = this.stype(); this.expect(')'); return s; }
    if (t.kind === 'id' && !SESSION_KEYWORDS.has(t.text)) { this.i++; return { t: 'name', name: t.text }; }
    throw new SessParseError(`expected a session type (!T. S, ?T. S, +{…}, &{…}, end, dual S or a name), found ${describeTok(t)}`, t.line);
  }

  private atomType(): SType {
    if (this.eat('(')) { const s = this.stype(); this.expect(')'); return s; }
    if (this.eat('dual')) return { t: 'dual', of: this.atomType() };
    if (this.eat('end')) return { t: 'end' };
    return { t: 'name', name: this.ident('a type name or a parenthesized type after dual') };
  }

  private block(): { body: Stmt[]; endLine: number } {
    this.expect('{');
    const body: Stmt[] = [];
    while (!this.is('}')) {
      if (this.tok.kind === 'eof') throw new SessParseError('expected “}”', this.tok.line);
      body.push(this.stmt());
    }
    const endLine = this.next().line;
    return { body, endLine };
  }

  private stmt(): Stmt {
    const t = this.tok, line = t.line, text = this.text(line);
    const done = <S extends Stmt>(s: S): S => { this.expect(';'); return s; };
    if (this.eat('send')) {
      const chan = this.ident('a channel');
      return done({ s: 'send', chan, value: this.expr(), line, text });
    }
    if (this.eat('select')) {
      const chan = this.ident('a channel');
      return done({ s: 'select', chan, label: this.ident('a label'), line, text });
    }
    if (this.eat('close')) return done({ s: 'close', chan: this.ident('a channel'), line, text });
    if (this.eat('print')) return done({ s: 'print', value: this.expr(), line, text });
    if (this.eat('new')) {
      this.expect('(');
      const a = this.ident('a name for one end of the channel');
      this.expect(',');
      const b = this.ident('a name for the other end');
      this.expect(')');
      this.expect(':', '“:” and the protocol of the channel');
      return done({ s: 'new', a, b, type: this.stype(), line, text });
    }
    if (this.eat('offer')) {
      const chan = this.ident('a channel');
      this.expect('{');
      const branches: { label: string; line: number; body: Stmt[] }[] = [];
      while (!this.is('}')) {
        const bl = this.tok.line;
        const label = this.ident('a label');
        this.expect('=>');
        branches.push({ label, line: bl, body: this.block().body });
      }
      const endLine = this.next().line;
      return { s: 'offer', chan, branches, endLine, line, text };
    }
    if (this.eat('if')) {
      const cond = this.expr();
      const th = this.block();
      let els: Stmt[] = [], elseLine: number | null = null, endLine = th.endLine;
      if (this.is('else')) {
        elseLine = this.next().line;
        if (this.is('if')) { const s = this.stmt(); els = [s]; endLine = (s as { endLine?: number }).endLine ?? s.line; } else { const b = this.block(); els = b.body; endLine = b.endLine; }
      }
      return { s: 'if', cond, then: th.body, else: els, elseLine, endLine, line, text };
    }
    if (this.eat('spawn')) {
      const proc = this.ident('a procedure');
      return done({ s: 'call', spawn: true, proc, args: this.args(), line, text });
    }
    const name = this.ident('a statement');
    if (this.is('(')) return done({ s: 'call', spawn: false, proc: name, args: this.args(), line, text });
    this.expect(':=', '“:=”, “(” or a statement');
    if (this.eat('recv')) return done({ s: 'recv', name, chan: this.ident('a channel'), line, text });
    return done({ s: 'assign', name, value: this.expr(), line, text });
  }

  private args(): Expr[] {
    this.expect('(');
    const args: Expr[] = [];
    if (!this.is(')')) do args.push(this.expr()); while (this.eat(','));
    this.expect(')');
    return args;
  }

  expr(prec = 1): Expr {
    let left = this.unary();
    for (;;) {
      const t = this.tok;
      const p = t.kind === 'sym' ? BIN_PREC[t.text] : undefined;
      if (p === undefined || p < prec) return left;
      this.i++;
      const right = this.expr(p + 1);
      left = { e: 'bin', op: t.text, left, right };
    }
  }

  private unary(): Expr {
    const t = this.tok;
    if (this.eat('-') || this.eat('!')) return { e: 'un', op: t.text as '-' | '!', arg: this.unary() };
    if (t.kind === 'num') { this.i++; return { e: 'int', value: Number(t.text) }; }
    if (this.eat('true')) return { e: 'bool', value: true };
    if (this.eat('false')) return { e: 'bool', value: false };
    if (this.eat('(')) { const x = this.expr(); this.expect(')'); return x; }
    if (t.kind === 'id' && !SESSION_KEYWORDS.has(t.text)) { this.i++; return { e: 'var', name: t.text }; }
    throw new SessParseError(`expected an expression, found ${describeTok(t)}`, t.line);
  }
}

export function parseSessions(src: string): SProgram {
  const prog = new Parser(lex(src), src.split('\n')).program();
  checkTypeDefs(prog);
  return prog;
}

export function parseSType(src: string): SType {
  const p = new Parser(lex(src), [src]);
  return p.stype();
}

export function tryParseSessions(src: string): { ok: true; program: SProgram } | { ok: false; error: SessParseError } {
  try { return { ok: true, program: parseSessions(src) }; } catch (e) {
    if (e instanceof SessParseError) return { ok: false, error: e };
    throw e;
  }
}

/** Every name a type uses is defined, and each definition is contractive (it unfolds to a step). */
function checkTypeDefs(prog: SProgram) {
  const defs = new Map<string, TypeDef>();
  for (const d of prog.types) {
    if (defs.has(d.name)) throw new SessParseError(`the type ${d.name} is defined twice`, d.line);
    defs.set(d.name, d);
  }
  const names = (T: SType, line: number) => {
    switch (T.t) {
      case 'send': case 'recv': names(T.cont, line); break;
      case 'select': case 'offer': for (const [, S] of T.branches) names(S, line); break;
      case 'dual': names(T.of, line); break;
      case 'name': if (!defs.has(T.name)) throw new SessParseError(`unknown type ${T.name}`, line); break;
    }
  };
  for (const d of prog.types) names(d.type, d.line);
  for (const p of prog.procs) {
    for (const q of p.params) if (q.type.t === 'session') names(q.type.s, p.line);
    const walk = (ss: Stmt[]) => {
      for (const s of ss) {
        if (s.s === 'new') names(s.type, s.line);
        if (s.s === 'offer') for (const b of s.branches) walk(b.body);
        if (s.s === 'if') { walk(s.then); walk(s.else); }
      }
    };
    walk(p.body);
  }
  const env = new Env(prog.types);
  for (const d of prog.types) {
    try { env.unfold({ t: 'name', name: d.name }); } catch {
      throw new SessParseError(`the type ${d.name} never says what to do: it unfolds to itself forever`, d.line);
    }
  }
}

// ---------- unfolding, duality and equality ----------

/** The dual protocol: what the other end of the channel does. */
export function dual(T: SType): SType {
  switch (T.t) {
    case 'send': return { t: 'recv', data: T.data, cont: dual(T.cont) };
    case 'recv': return { t: 'send', data: T.data, cont: dual(T.cont) };
    case 'select': return { t: 'offer', branches: T.branches.map(([l, S]) => [l, dual(S)]) };
    case 'offer': return { t: 'select', branches: T.branches.map(([l, S]) => [l, dual(S)]) };
    case 'end': return T;
    case 'name': return { t: 'dual', of: T };
    case 'dual': return T.of;
  }
}

export class Env {
  private defs: Map<string, SType>;
  constructor(types: TypeDef[]) { this.defs = new Map(types.map((d) => [d.name, d.type])); }

  /** Unfold names and duals until the type shows its first step. */
  unfold(T: SType): Exclude<SType, { t: 'name' } | { t: 'dual' }> {
    for (let n = 0; n < 100; n++) {
      if (T.t === 'name') {
        const d = this.defs.get(T.name);
        if (!d) throw new Error(`unknown type ${T.name}`);
        T = d;
      } else if (T.t === 'dual') {
        const inner: SType = T.of.t === 'name' ? (this.defs.get(T.of.name) ?? T.of) : T.of;
        if (inner === T.of && T.of.t === 'name') throw new Error(`unknown type ${T.of.name}`);
        T = dual(inner);
      } else return T;
    }
    throw new Error('the type does not unfold');
  }

  /** Equality of protocols, coinductively: a pair already being compared counts as equal. */
  equal(A: SType, B: SType, seen = new Set<string>()): boolean {
    const key = `${printSType(A)} ≡ ${printSType(B)}`;
    if (seen.has(key)) return true;
    seen.add(key);
    const a = this.unfold(A), b = this.unfold(B);
    if (a.t !== b.t) return false;
    switch (a.t) {
      case 'end': return true;
      case 'send': case 'recv': {
        const bb = b as typeof a;
        return a.data === bb.data && this.equal(a.cont, bb.cont, seen);
      }
      case 'select': case 'offer': {
        const bb = b as typeof a;
        if (a.branches.length !== bb.branches.length) return false;
        return a.branches.every(([l, S]) => { const o = bb.branches.find(([m]) => m === l); return !!o && this.equal(S, o[1], seen); });
      }
    }
  }
}

/** What a protocol asks for next, in words. */
export function nextStep(T: SType, env: Env): string {
  const u = env.unfold(T);
  switch (u.t) {
    case 'send': return `send ${article(u.data)}`;
    case 'recv': return `receive ${article(u.data)}`;
    case 'select': return `choose one of ${u.branches.map(([l]) => l).join(', ')}`;
    case 'offer': return `offer a choice of ${u.branches.map(([l]) => l).join(', ')}`;
    case 'end': return 'close';
  }
}
const article = (d: DataType) => (d === 'Int' ? 'an Int' : 'a Bool');

// ---------- the checker ----------

export type Mode = 'sessions' | 'tree';

export interface SessError { line: number; message: string }

/** One row of a procedure's protocol table: a statement and each channel's protocol after it. */
export interface ProtoRow {
  line: number;
  text: string;
  depth: number;
  /** Per channel: the protocol left, or what happened to the end (closed, given to f). */
  chans: Map<string, { text: string; state: 'open' | 'gone' | 'changed' }>;
  errors: string[];
}

export interface ProcResult {
  proc: Proc;
  ok: boolean;
  errors: SessError[];
  /** The channel ends of the procedure, in order: parameters, then those `new` creates. */
  chans: { name: string; type: string }[];
  rows: ProtoRow[];
}

/** An open end and its protocol, or an end that's gone (closed, given away, or lost track of after an error). */
type ChanState = { type: SType; gone: null; poisoned?: false } | { type: null; gone: string; poisoned?: boolean };
interface Scope {
  chans: Map<string, ChanState>;
  data: Map<string, DataType>;
  /** For tree mode: the other end of each channel this process created with `new`. */
  partner: Map<string, string>;
}

const cloneScope = (s: Scope): Scope => ({ chans: new Map(s.chans), data: new Map(s.data), partner: s.partner });

class ProcChecker {
  errors: SessError[] = [];
  rows: ProtoRow[] = [];
  chanNames: { name: string; type: string }[] = [];
  /** For each end created by `new (a, b)`: 0 for a, 1 for b. */
  private pairOrder = new Map<string, number>();
  /** Tree mode: the ends already reported as talking to their own process, so each pair is reported once. */
  private selfTalk = new Set<string>();
  private procs: Map<string, Proc>;

  constructor(private prog: SProgram, private env: Env, private mode: Mode, private proc: Proc) {
    this.procs = new Map(prog.procs.map((p) => [p.name, p]));
  }

  run(): void {
    const scope: Scope = { chans: new Map(), data: new Map(), partner: new Map() };
    const seen = new Set<string>();
    for (const p of this.proc.params) {
      if (seen.has(p.name)) this.err(this.proc.line, `the parameter ${p.name} appears twice`);
      seen.add(p.name);
      if (p.type.t === 'data') scope.data.set(p.name, p.type.data);
      else { scope.chans.set(p.name, { type: p.type.s, gone: null }); this.chanNames.push({ name: p.name, type: printSType(p.type.s) }); }
    }
    this.rows.push({ line: this.proc.line, text: this.lineText(this.proc.line), depth: 0, chans: this.snapshot(scope, new Set()), errors: [] });
    const out = this.block(this.proc.body, scope, 1);
    if (out) this.finish(out, this.proc.endLine, `the end of ${this.proc.name}`);
  }

  private lineText(line: number) { return `proc ${this.proc.name}(${this.proc.params.map((p) => `${p.name} : ${printPType(p.type)}`).join(', ')})`; }

  private err(line: number, message: string, row?: ProtoRow) {
    if (!this.errors.some((e) => e.line === line && e.message === message)) this.errors.push({ line, message });
    if (row && !row.errors.includes(message)) row.errors.push(message);
  }

  private snapshot(scope: Scope, changed: Set<string>): ProtoRow['chans'] {
    const m: ProtoRow['chans'] = new Map();
    for (const [n, c] of scope.chans) m.set(n, c.type ? { text: printSType(c.type), state: changed.has(n) ? 'changed' : 'open' } : { text: c.gone, state: 'gone' });
    return m;
  }

  /** At the end of a body: every end must be closed or given away (no weakening). */
  private finish(scope: Scope, line: number, where: string) {
    const row: ProtoRow = { line, text: '}', depth: 0, chans: this.snapshot(scope, new Set()), errors: [] };
    for (const [n, c] of scope.chans) {
      if (!c.type) continue;
      const u = this.env.unfold(c.type);
      this.err(line, u.t === 'end'
        ? `${n} is at end but was never closed: write close ${n};`
        : `${n} is still at ${printSType(c.type)} at ${where}: its session isn't finished (next: ${nextStep(c.type, this.env)}). A channel end must be used until it's closed, or given to another procedure`, row);
    }
    this.rows.push(row);
  }

  /** Check a block; returns the scope after it, or null if it can't continue. */
  private block(ss: Stmt[], scope: Scope, depth: number): Scope | null {
    let cur = scope;
    for (const s of ss) cur = this.stmt(s, cur, depth);
    return cur;
  }

  private chan(scope: Scope, name: string, line: number, row: ProtoRow): SType | null {
    const c = scope.chans.get(name);
    if (!c) {
      this.err(line, scope.data.has(name) ? `${name} is a ${scope.data.get(name)}, not a channel` : `unknown channel ${name}`, row);
      return null;
    }
    if (!c.type) { if (!c.poisoned) this.err(line, `cannot use ${name}: it was ${c.gone}`, row); return null; }
    return c.type;
  }

  /** Tree mode: a process must not hold both ends of a channel when it talks on one. */
  private treeUse(scope: Scope, name: string, line: number, row: ProtoRow) {
    if (this.mode !== 'tree') return;
    const p = scope.partner.get(name);
    if (!p || this.selfTalk.has(name)) return;
    if (scope.chans.get(p)?.type) this.selfTalk.add(name).add(p), this.err(line, `${name} and ${p} are the two ends of one channel, and this process holds both: it would talk to itself. In a tree of processes, give one end to a spawned process first`, row);
  }

  private exprType(x: Expr, scope: Scope, line: number, row: ProtoRow): DataType | null {
    switch (x.e) {
      case 'int': return 'Int';
      case 'bool': return 'Bool';
      case 'var': {
        const d = scope.data.get(x.name);
        if (d) return d;
        if (scope.chans.has(x.name)) { this.err(line, `${x.name} is a channel: channels can't be used in expressions`, row); return null; }
        this.err(line, `unknown variable ${x.name}`, row);
        return null;
      }
      case 'un': {
        const want: DataType = x.op === '-' ? 'Int' : 'Bool';
        const a = this.exprType(x.arg, scope, line, row);
        if (a && a !== want) { this.err(line, `${x.op} needs ${article(want)}, but ${printExpr(x.arg)} is ${article(a)}`, row); return null; }
        return want;
      }
      case 'bin': {
        const a = this.exprType(x.left, scope, line, row), b = this.exprType(x.right, scope, line, row);
        if (!a || !b) return null;
        if (x.op === '==' || x.op === '!=') {
          if (a !== b) { this.err(line, `${x.op} compares two values of the same type, but ${printExpr(x.left)} is ${article(a)} and ${printExpr(x.right)} is ${article(b)}`, row); return null; }
          return 'Bool';
        }
        const want: DataType = x.op === '&&' || x.op === '||' ? 'Bool' : 'Int';
        for (const [s, t] of [[x.left, a], [x.right, b]] as const) {
          if (t !== want) { this.err(line, `${x.op} needs ${article(want)}, but ${printExpr(s)} is ${article(t)}`, row); return null; }
        }
        return ['<', '<=', '>', '>='].includes(x.op) ? 'Bool' : want;
      }
    }
  }

  private stmt(s: Stmt, scope: Scope, depth: number): Scope {
    const row: ProtoRow = { line: s.line, text: s.text, depth, chans: new Map(), errors: [] };
    const changed = new Set<string>();
    let out = cloneScope(scope);
    const set = (n: string, T: SType) => { out.chans.set(n, { type: T, gone: null }); changed.add(n); };
    const gone = (n: string, why: string) => { out.chans.set(n, { type: null, gone: why }); changed.add(n); };
    // After a protocol error on an end, the checker stops following it, so one mistake gives one error.
    const lost = (n: string) => { out.chans.set(n, { type: null, gone: `not followed after the error on line ${s.line}`, poisoned: true }); changed.add(n); };
    const push = () => { row.chans = this.snapshot(out, changed); this.rows.push(row); };

    switch (s.s) {
      case 'send': case 'recv': {
        const T = this.chan(scope, s.chan, s.line, row);
        const v = s.s === 'send' ? this.exprType(s.value, scope, s.line, row) : null;
        if (T) {
          this.treeUse(scope, s.chan, s.line, row);
          const u = this.env.unfold(T);
          if (u.t !== s.s) {
            this.err(s.line, `${s.chan} is at ${printSType(T)}: the next step is to ${nextStep(T, this.env)}, not to ${s.s === 'send' ? 'send' : 'receive'}`, row);
            lost(s.chan);
          } else {
            if (s.s === 'send') {
              if (v && v !== u.data) this.err(s.line, `${s.chan} must send ${article(u.data)} here, but ${printExpr(s.value)} is ${article(v)}`, row);
            } else {
              if (scope.chans.has(s.name)) this.err(s.line, `${s.name} is a channel: choose another name for the value received`, row);
              else {
                const old = scope.data.get(s.name);
                if (old && old !== u.data) this.err(s.line, `${s.name} is ${article(old)}, and ${s.chan} receives ${article(u.data)}`, row);
                out.data.set(s.name, u.data);
              }
            }
            set(s.chan, u.cont);
          }
        }
        push();
        return out;
      }
      case 'select': {
        const T = this.chan(scope, s.chan, s.line, row);
        if (T) {
          this.treeUse(scope, s.chan, s.line, row);
          const u = this.env.unfold(T);
          if (u.t !== 'select') { this.err(s.line, `${s.chan} is at ${printSType(T)}: the next step is to ${nextStep(T, this.env)}, not to choose`, row); lost(s.chan); }
          else {
            const b = u.branches.find(([l]) => l === s.label);
            if (!b) { this.err(s.line, `${s.chan} can choose ${u.branches.map(([l]) => l).join(', ')}, not ${s.label}`, row); lost(s.chan); }
            else set(s.chan, b[1]);
          }
        }
        push();
        return out;
      }
      case 'close': {
        const T = this.chan(scope, s.chan, s.line, row);
        if (T) {
          this.treeUse(scope, s.chan, s.line, row);
          const u = this.env.unfold(T);
          if (u.t !== 'end') { this.err(s.line, `cannot close ${s.chan}: its protocol isn't finished, it is at ${printSType(T)} (next: ${nextStep(T, this.env)})`, row); lost(s.chan); }
          else gone(s.chan, `closed on line ${s.line}`);
        }
        push();
        return out;
      }
      case 'new': {
        if (s.a === s.b) this.err(s.line, 'the two ends of a channel need different names', row);
        for (const n of [s.a, s.b]) {
          if (scope.data.has(n)) this.err(s.line, `${n} is already a ${scope.data.get(n)}`, row);
          const c = scope.chans.get(n);
          if (c?.type) this.err(s.line, `${n} is already an open channel end: it would be lost`, row);
          if (!this.chanNames.some((x) => x.name === n)) this.chanNames.push({ name: n, type: n === s.a ? printSType(s.type) : printSType(dual(s.type)) });
        }
        set(s.a, s.type);
        set(s.b, dual(s.type));
        out.partner = new Map(out.partner);
        out.partner.set(s.a, s.b);
        out.partner.set(s.b, s.a);
        this.pairOrder.set(s.a, 0);
        this.pairOrder.set(s.b, 1);
        push();
        return out;
      }
      case 'call': {
        const p = this.procs.get(s.proc);
        if (!p) { this.err(s.line, `unknown procedure ${s.proc}`, row); push(); return out; }
        if (p.params.length !== s.args.length) {
          this.err(s.line, `${s.proc} takes ${p.params.length} argument${p.params.length === 1 ? '' : 's'}, not ${s.args.length}`, row);
          push();
          return out;
        }
        const given: string[] = [];
        for (const [i, q] of p.params.entries()) {
          const a = s.args[i];
          if (q.type.t === 'data') {
            const t = this.exprType(a, scope, s.line, row);
            if (t && t !== q.type.data) this.err(s.line, `${s.proc} expects ${article(q.type.data)} for ${q.name}, but ${printExpr(a)} is ${article(t)}`, row);
            continue;
          }
          if (a.e !== 'var' || !scope.chans.has(a.name)) {
            this.err(s.line, `${s.proc} expects a channel end for ${q.name}, but ${printExpr(a)} is not a channel`, row);
            continue;
          }
          if (given.includes(a.name)) { this.err(s.line, `${a.name} is given twice: a channel end can only go to one place`, row); continue; }
          const T = this.chan(scope, a.name, s.line, row);
          if (!T) continue;
          given.push(a.name);
          if (!this.env.equal(T, q.type.s)) { this.err(s.line, `${s.proc} expects ${q.name} at ${printSType(q.type.s)}, but ${a.name} is at ${printSType(T)}`, row); lost(a.name); }
          else gone(a.name, `given to ${s.proc} on line ${s.line}`);
        }
        if (this.mode === 'tree') this.treeCall(s.spawn, s.proc, given, scope, s.line, row);
        push();
        return out;
      }
      case 'assign': {
        if (scope.chans.has(s.name)) this.err(s.line, `${s.name} is a channel: choose another name`, row);
        const t = this.exprType(s.value, scope, s.line, row);
        const old = scope.data.get(s.name);
        if (t && old && old !== t) this.err(s.line, `${s.name} is ${article(old)}, and ${printExpr(s.value)} is ${article(t)}`, row);
        if (t && !scope.chans.has(s.name)) out.data.set(s.name, t);
        push();
        return out;
      }
      case 'print': {
        this.exprType(s.value, scope, s.line, row);
        push();
        return out;
      }
      case 'if': {
        const t = this.exprType(s.cond, scope, s.line, row);
        if (t && t !== 'Bool') this.err(s.line, `the condition of an if is a Bool, but ${printExpr(s.cond)} is an Int`, row);
        push();
        const a = this.block(s.then, cloneScope(scope), depth + 1)!;
        if (s.elseLine !== null) this.rows.push({ line: s.elseLine, text: '} else {', depth, chans: this.snapshot(scope, new Set()), errors: [] });
        const b = this.block(s.else, cloneScope(scope), depth + 1)!;
        return this.join(scope, [['the then branch', a], ['the else branch', b]], s.endLine, depth, 'if');
      }
      case 'offer': {
        const T = this.chan(scope, s.chan, s.line, row);
        let branches: [string, SType][] | null = null;
        if (T) {
          this.treeUse(scope, s.chan, s.line, row);
          const u = this.env.unfold(T);
          if (u.t !== 'offer') { this.err(s.line, `${s.chan} is at ${printSType(T)}: the next step is to ${nextStep(T, this.env)}, not to offer a choice`, row); lost(s.chan); }
          else {
            branches = u.branches;
            const have = s.branches.map((b) => b.label);
            for (const [l] of u.branches) if (!have.includes(l)) this.err(s.line, `the offer on ${s.chan} has no branch for ${l}: the other end may choose it`, row);
            for (const b of s.branches) if (!u.branches.some(([l]) => l === b.label)) this.err(b.line, `${s.chan}'s protocol has no choice named ${b.label}`, row);
          }
        }
        push();
        const outs: [string, Scope][] = [];
        for (const b of s.branches) {
          const inner = cloneScope(out);
          const S = branches?.find(([l]) => l === b.label)?.[1];
          const ch = new Set<string>();
          if (S) { inner.chans.set(s.chan, { type: S, gone: null }); ch.add(s.chan); }
          this.rows.push({ line: b.line, text: `${b.label} =>`, depth: depth + 1, chans: this.snapshot(inner, ch), errors: [] });
          outs.push([`the branch ${b.label}`, this.block(b.body, inner, depth + 2)!]);
        }
        if (!outs.length) return out;
        return this.join(out, outs, s.endLine, depth, 'offer');
      }
    }
  }

  /** Tree mode, at a call or spawn: the channels between this process and the new one. */
  private treeCall(spawn: boolean, proc: string, given: string[], scope: Scope, line: number, row: ProtoRow) {
    for (const n of given) {
      const p = scope.partner.get(n);
      if (p && given.includes(p) && n < p) this.err(line, `${n} and ${p} are the two ends of one channel, both given to ${proc}: it would talk to itself`, row);
    }
    const kept = given.filter((n) => { const p = scope.partner.get(n); return p && !given.includes(p) && scope.chans.get(p)?.type; });
    if (!spawn) {
      for (const n of kept) this.err(line, `${proc} is called, so it runs in this process, which still holds ${scope.partner.get(n)}, the other end of ${n}: this process would talk to itself. Spawn ${proc} instead, or give it both`, row);
      return;
    }
    if (kept.length > 1) {
      const pair = (n: string) => { const p = scope.partner.get(n)!; return this.pairOrder.get(n) === 0 ? `${n}–${p}` : `${p}–${n}`; };
      this.err(line, `${proc} would share ${kept.length} channels with this process (${kept.map(pair).join(', ')}): in a tree of processes, two processes share at most one channel`, row);
    }
  }

  private join(before: Scope, outs: [string, Scope][], line: number, depth: number, what: string): Scope {
    const [firstName, first] = outs[0];
    const row: ProtoRow = { line, text: '}', depth, chans: new Map(), errors: [] };
    for (const [name, sc] of outs.slice(1)) {
      for (const n of before.chans.keys()) {
        const a = first.chans.get(n)!, b = sc.chans.get(n)!;
        const desc = (c: ChanState) => (c.type ? `at ${printSType(c.type)}` : c.gone);
        if (a.poisoned || b.poisoned) continue;
        const same = a.type && b.type ? this.env.equal(a.type, b.type) : !a.type && !b.type;
        if (!same) this.err(line, `after the ${what}, ${n} must be in the same state in every branch, but it is ${desc(a)} in ${firstName} and ${desc(b)} in ${name}`, row);
      }
    }
    // Channels created inside a branch must be finished inside it.
    for (const [name, sc] of outs) {
      for (const [n, c] of sc.chans) {
        if (!before.chans.has(n) && c.type) this.err(line, `${n} is still at ${printSType(c.type)} at the end of ${name}: its session isn't finished (next: ${nextStep(c.type, this.env)})`, row);
      }
    }
    const out: Scope = { chans: new Map([...before.chans.keys()].map((n) => {
      const cs = outs.map(([, sc]) => sc.chans.get(n)!);
      const c = first.chans.get(n)!;
      const bad = cs.find((x) => x.poisoned);
      if (bad) return [n, bad];
      return [n, !c.type && cs.some((x) => x.gone !== c.gone) ? { type: null, gone: `finished in every branch of the ${what}` } : c];
    })), data: new Map(before.data), partner: before.partner };
    for (const [n, t] of first.data) if (outs.every(([, sc]) => sc.data.get(n) === t)) out.data.set(n, t);
    row.chans = this.snapshot(out, new Set());
    this.rows.push(row);
    return out;
  }
}

export function checkSessions(prog: SProgram, mode: Mode = 'sessions'): ProcResult[] {
  const env = new Env(prog.types);
  const names = new Set<string>();
  return prog.procs.map((proc) => {
    const c = new ProcChecker(prog, env, mode, proc);
    if (names.has(proc.name)) c.errors.push({ line: proc.line, message: `the procedure ${proc.name} is defined twice` });
    names.add(proc.name);
    c.run();
    c.errors.sort((a, b) => a.line - b.line);
    return { proc, ok: c.errors.length === 0, errors: c.errors, chans: c.chanNames, rows: c.rows };
  });
}

export const checkSessionsSource = (src: string, mode: Mode = 'sessions') => checkSessions(parseSessions(src), mode);

// ---------- the interpreter ----------

type Msg = { k: 'val'; v: number | boolean } | { k: 'label'; l: string } | { k: 'close' };
interface Endpoint { id: number; name: string; inbox: Msg[]; peer: Endpoint | null; closed: boolean; owner: number }
type Value = number | boolean | Endpoint;

export interface RunEvent {
  /** The thread that acts: its index in `threads`. */
  thread: number;
  line: number;
  text: string;
  kind: 'send' | 'recv' | 'select' | 'offer' | 'close' | 'new' | 'spawn' | 'print' | 'call';
}

export interface RunResult {
  threads: string[];
  events: RunEvent[];
  outcome: 'done' | 'deadlock' | 'wrong' | 'limit';
  /** Why the run stopped, in words. */
  message: string;
  /** Problems found at the end: messages never received, channels never closed. */
  leftovers: string[];
  printed: string[];
  /** Each channel and the two threads that held its ends last. */
  links: { a: string; b: string; threadA: number; threadB: number }[];
}

class Wrong extends Error {}
class LimitError extends Error {}

/** A thread stops when it must wait for a message (chan), or after each event, to let others run (chan null). */
type Wait = { chan: Endpoint | null; line: number; what: string };

interface Thread { id: number; name: string; gen: Generator<Wait, void, void>; done: boolean; waiting: Wait | null }

export function runSessions(prog: SProgram, opts: { main?: string; maxSteps?: number } = {}): RunResult {
  const procs = new Map(prog.procs.map((p) => [p.name, p]));
  const threads: Thread[] = [];
  const events: RunEvent[] = [];
  const printed: string[] = [];
  const endpoints: Endpoint[] = [];
  const counts = new Map<string, number>();
  let steps = 0;
  const maxSteps = opts.maxSteps ?? 5000;
  const main = procs.get(opts.main ?? 'main');
  const result = (outcome: RunResult['outcome'], message: string, leftovers: string[] = []): RunResult => {
    const links: RunResult['links'] = [];
    for (const e of endpoints) if (e.peer && e.id < e.peer.id) links.push({ a: e.name, b: e.peer.name, threadA: e.owner, threadB: e.peer.owner });
    return { threads: threads.map((t) => t.name), events, outcome, message, leftovers, printed, links };
  };
  if (!main) return result('wrong', `there is no procedure ${opts.main ?? 'main'} to run`);
  if (main.params.length) return result('wrong', `${main.name} takes parameters: the run starts with a procedure without any`);

  const show = (v: Value) => (typeof v === 'object' ? v.name : String(v));
  const fresh = (n: string) => { const k = (counts.get(n) ?? 0) + 1; counts.set(n, k); return k === 1 ? n : `${n}${k}`; };

  const evalE = (x: Expr, vars: Map<string, Value>, line: number): number | boolean => {
    switch (x.e) {
      case 'int': return x.value;
      case 'bool': return x.value;
      case 'var': {
        const v = vars.get(x.name);
        if (v === undefined) throw new Wrong(`line ${line}: ${x.name} has no value`);
        if (typeof v === 'object') throw new Wrong(`line ${line}: ${x.name} is a channel, used as a value`);
        return v;
      }
      case 'un': {
        const a = evalE(x.arg, vars, line);
        if (x.op === '-') { if (typeof a !== 'number') throw new Wrong(`line ${line}: - applied to ${a}`); return -a; }
        if (typeof a !== 'boolean') throw new Wrong(`line ${line}: ! applied to ${a}`);
        return !a;
      }
      case 'bin': {
        const a = evalE(x.left, vars, line), b = evalE(x.right, vars, line);
        if (x.op === '==') return a === b;
        if (x.op === '!=') return a !== b;
        if (x.op === '&&' || x.op === '||') {
          if (typeof a !== 'boolean' || typeof b !== 'boolean') throw new Wrong(`line ${line}: ${x.op} applied to ${a} and ${b}`);
          return x.op === '&&' ? a && b : a || b;
        }
        if (typeof a !== 'number' || typeof b !== 'number') throw new Wrong(`line ${line}: ${x.op} applied to ${a} and ${b}`);
        switch (x.op) {
          case '+': return a + b;
          case '-': return a - b;
          case '*': return a * b;
          case '<': return a < b;
          case '<=': return a <= b;
          case '>': return a > b;
          default: return a >= b;
        }
      }
    }
  };

  const getChan = (vars: Map<string, Value>, name: string, line: number): Endpoint => {
    const v = vars.get(name);
    if (typeof v !== 'object') throw new Wrong(`line ${line}: ${name} is not a channel`);
    if (v.closed) throw new Wrong(`line ${line}: ${v.name} is used after it was closed`);
    return v;
  };

  const describeMsg = (m: Msg) => (m.k === 'val' ? `the value ${m.v}` : m.k === 'label' ? `the choice ${m.l}` : 'the end of the session');

  function* receive(t: Thread, ch: Endpoint, line: number, what: string): Generator<Wait, Msg, void> {
    while (!ch.inbox.length) {
      if (!ch.peer) throw new Wrong(`line ${line}: ${ch.name} has no other end`);
      yield { chan: ch, line, what };
    }
    return ch.inbox.shift()!;
  }

  function* exec(t: Thread, ss: Stmt[], vars: Map<string, Value>): Generator<Wait, void, void> {
    for (const s of ss) {
      if (++steps > maxSteps) throw new LimitError();
      const ev = (kind: RunEvent['kind'], text: string) => events.push({ thread: t.id, line: s.line, text, kind });
      const before = events.length;
      switch (s.s) {
        case 'send': {
          const ch = getChan(vars, s.chan, s.line);
          const v = evalE(s.value, vars, s.line);
          ch.peer!.inbox.push({ k: 'val', v });
          ev('send', `sends ${v} on ${ch.name}`);
          break;
        }
        case 'recv': {
          const ch = getChan(vars, s.chan, s.line);
          const m = yield* receive(t, ch, s.line, `receive on ${ch.name}`);
          if (m.k !== 'val') throw new Wrong(`line ${s.line}: ${t.name} waits for a value on ${ch.name}, but receives ${describeMsg(m)}`);
          vars.set(s.name, m.v);
          ev('recv', `receives ${m.v} on ${ch.name}`);
          break;
        }
        case 'select': {
          const ch = getChan(vars, s.chan, s.line);
          ch.peer!.inbox.push({ k: 'label', l: s.label });
          ev('select', `chooses ${s.label} on ${ch.name}`);
          break;
        }
        case 'offer': {
          const ch = getChan(vars, s.chan, s.line);
          const m = yield* receive(t, ch, s.line, `a choice on ${ch.name}`);
          if (m.k !== 'label') throw new Wrong(`line ${s.line}: ${t.name} waits for a choice on ${ch.name}, but receives ${describeMsg(m)}`);
          const b = s.branches.find((x) => x.label === m.l);
          if (!b) throw new Wrong(`line ${s.line}: ${t.name} offers no branch for the choice ${m.l}`);
          ev('offer', `is told ${m.l} on ${ch.name}`);
          yield* exec(t, b.body, vars);
          break;
        }
        case 'close': {
          const ch = getChan(vars, s.chan, s.line);
          if (ch.inbox.length && ch.inbox[0].k !== 'close') throw new Wrong(`line ${s.line}: ${t.name} closes ${ch.name}, but ${describeMsg(ch.inbox[0])} is waiting there, unread`);
          ch.closed = true;
          if (ch.inbox.length) ch.inbox.shift();
          else ch.peer!.inbox.push({ k: 'close' });
          ev('close', `closes ${ch.name}`);
          break;
        }
        case 'new': {
          const a: Endpoint = { id: endpoints.length, name: fresh(s.a), inbox: [], peer: null, closed: false, owner: t.id };
          const b: Endpoint = { id: endpoints.length + 1, name: fresh(s.b), inbox: [], peer: a, closed: false, owner: t.id };
          a.peer = b;
          endpoints.push(a, b);
          vars.set(s.a, a);
          vars.set(s.b, b);
          ev('new', `creates a channel: ${a.name} and ${b.name}`);
          break;
        }
        case 'call': {
          const p = procs.get(s.proc);
          if (!p) throw new Wrong(`line ${s.line}: unknown procedure ${s.proc}`);
          if (p.params.length !== s.args.length) throw new Wrong(`line ${s.line}: ${s.proc} takes ${p.params.length} arguments`);
          const inner = new Map<string, Value>();
          const passed: string[] = [];
          for (const [i, q] of p.params.entries()) {
            const a = s.args[i];
            if (a.e === 'var' && typeof vars.get(a.name) === 'object') {
              const ch = getChan(vars, a.name, s.line);
              inner.set(q.name, ch);
              passed.push(ch.name);
            } else inner.set(q.name, evalE(a, vars, s.line));
          }
          if (s.spawn) {
            const id = threads.length;
            const nt: Thread = { id, name: `${p.name}${(counts.get('#' + p.name) ?? 0) + 1 > 1 ? '#' + ((counts.get('#' + p.name) ?? 0) + 1) : ''}`, gen: null!, done: false, waiting: null };
            counts.set('#' + p.name, (counts.get('#' + p.name) ?? 0) + 1);
            for (const v of inner.values()) if (typeof v === 'object') v.owner = id;
            nt.gen = exec(nt, p.body, inner);
            threads.push(nt);
            ev('spawn', `spawns ${nt.name}(${s.args.map((a, i) => (typeof inner.get(p.params[i].name) === 'object' ? passed.shift() : printExpr(a))).join(', ')})`);
          } else {
            yield* exec(t, p.body, inner);
          }
          break;
        }
        case 'assign': vars.set(s.name, evalE(s.value, vars, s.line)); break;
        case 'print': {
          const v = evalE(s.value, vars, s.line);
          printed.push(String(v));
          ev('print', `prints ${show(v)}`);
          break;
        }
        case 'if': {
          const c = evalE(s.cond, vars, s.line);
          if (typeof c !== 'boolean') throw new Wrong(`line ${s.line}: the condition is ${c}, not a boolean`);
          yield* exec(t, c ? s.then : s.else, vars);
          break;
        }
      }
      if (events.length > before && s.s !== 'offer' && s.s !== 'if' && !(s.s === 'call' && !s.spawn)) yield { chan: null, line: s.line, what: '' };
    }
  }

  const t0: Thread = { id: 0, name: main.name, gen: null!, done: false, waiting: null };
  t0.gen = exec(t0, main.body, new Map());
  threads.push(t0);
  try {
    for (;;) {
      let progress = false;
      for (let i = 0; i < threads.length; i++) {
        const t = threads[i];
        if (t.done) continue;
        if (t.waiting?.chan && !t.waiting.chan.inbox.length) continue;
        const before = events.length;
        const r = t.gen.next();
        if (r.done) { t.done = true; t.waiting = null; progress = true; continue; }
        t.waiting = r.value.chan ? r.value : null;
        if (events.length > before) progress = true;
      }
      if (threads.every((t) => t.done)) break;
      if (!progress) {
        const waits = threads.filter((t) => !t.done).map((t) => `${t.name} waits to ${t.waiting!.what} (line ${t.waiting!.line})`);
        return result('deadlock', `Deadlock: every process is waiting. ${waits.join('; ')}.`);
      }
    }
  } catch (e) {
    if (e instanceof Wrong) return result('wrong', `Went wrong at ${e.message}`);
    if (e instanceof LimitError) return result('limit', `Stopped after ${maxSteps} steps: the processes may run forever`);
    throw e;
  }
  const leftovers: string[] = [];
  for (const e of endpoints) {
    const unread = e.inbox.filter((m) => m.k !== 'close');
    if (unread.length) leftovers.push(`${unread.map(describeMsg).join(', ')} sent to ${e.name}, never received`);
    if (!e.closed) leftovers.push(`${e.name} was never closed`);
  }
  return result('done', leftovers.length ? 'Every process finished, but some sessions were left unfinished' : 'Every process finished, and every session was closed', leftovers);
}

export const runSessionsSource = (src: string, opts: { main?: string; maxSteps?: number } = {}) => runSessions(parseSessions(src), opts);

/** A procedure's protocol table as text, for the tests. */
export function protocolText(r: ProcResult): string[] {
  return r.rows.map((row) => {
    const cs = [...row.chans].map(([n, c]) => `${n}: ${c.text}`).join(' | ');
    return `${row.line} ${'  '.repeat(row.depth)}${row.text}${cs ? '  ⟶  ' + cs : ''}${row.errors.length ? '  ✗ ' + row.errors.join(' / ') : ''}`;
  });
}

/** A run as text, for the tests. */
export function runText(r: RunResult): string[] {
  return [...r.events.map((e) => `${r.threads[e.thread]}: ${e.text}`), r.message, ...r.leftovers];
}
