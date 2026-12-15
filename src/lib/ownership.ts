// Ownership and borrowing (chapter 24): a small Rust-like language and its borrow checker.
//
// Values of atomic types (File, Str, Vec…) are owned: using one by value moves it, and the variable
// can't be used again (affine types, chapter 23). Int, Bool, () and shared references are Copy.
// `&x` and `&mut x` borrow x: each borrow expression creates a loan, and a reference holds the set of
// loans it may come from. A loan is live wherever a variable that holds it is live (will be used
// later), and the set of program points where it's live is its region (its lifetime). The checker
// reports any action on a variable that conflicts with a live loan of it: writing, moving, or
// dropping a borrowed variable, or using a mutably borrowed one.
//
// The checker works on a control-flow graph: each function body is lowered to points, one action
// each; liveness is computed backward, and the state of each variable (moved or not, the loans it
// holds) forward. This is the non-lexical lifetimes (NLL) design of rustc, without loops, structs
// or field paths.

// ---------- syntax ----------

export type OType =
  | { tag: 'Int' }
  | { tag: 'Bool' }
  | { tag: 'Unit' }
  | { tag: 'Atom'; name: string }
  /** A reference. `region` is a lifetime name ('a) in a signature, null when elided or inside a body. */
  | { tag: 'Ref'; mut: boolean; region: string | null; to: OType };

export interface Place { deref: boolean; name: string }

export type OExpr = { line: number } & (
  | { tag: 'Int'; value: number }
  | { tag: 'Bool'; value: boolean }
  | { tag: 'Unit' }
  | { tag: 'Var'; name: string }
  | { tag: 'Borrow'; mut: boolean; place: Place }
  | { tag: 'Deref'; arg: OExpr }
  | { tag: 'Call'; fn: string; args: OExpr[] }
  | { tag: 'Block'; block: OBlock }
  | { tag: 'If'; cond: OExpr; then: OBlock; else: OBlock | null });

export type OStmt = { line: number } & (
  | { tag: 'Let'; mut: boolean; name: string; value: OExpr }
  | { tag: 'Assign'; deref: boolean; name: string; value: OExpr }
  | { tag: 'Expr'; expr: OExpr });

export interface OBlock { stmts: OStmt[]; tail: OExpr | null; line: number; endLine: number }

export interface OParam { name: string; mut: boolean; type: OType }

export interface OFn {
  name: string;
  lifetimes: string[];
  params: OParam[];
  ret: OType;
  /** null for `extern fn`: a function whose body we don't see. */
  body: OBlock | null;
  line: number;
}

export interface OProgram { fns: OFn[] }

// ---------- printing ----------

export function printType(T: OType): string {
  switch (T.tag) {
    case 'Int': return 'Int';
    case 'Bool': return 'Bool';
    case 'Unit': return '()';
    case 'Atom': return T.name;
    case 'Ref': return `&${T.region ? T.region + ' ' : ''}${T.mut ? 'mut ' : ''}${printType(T.to)}`;
  }
}

const printPlace = (p: Place) => (p.deref ? '*' : '') + p.name;

export function printExpr(e: OExpr): string {
  switch (e.tag) {
    case 'Int': return String(e.value);
    case 'Bool': return String(e.value);
    case 'Unit': return '()';
    case 'Var': return e.name;
    case 'Borrow': return `&${e.mut ? 'mut ' : ''}${printPlace(e.place)}`;
    case 'Deref': return `*${printExpr(e.arg)}`;
    case 'Call': return `${e.fn}(${e.args.map(printExpr).join(', ')})`;
    case 'Block': return `{ … }`;
    case 'If': return `if ${printExpr(e.cond)} { … } else { … }`;
  }
}

export function printSignature(f: OFn): string {
  const lts = f.lifetimes.length ? `<${f.lifetimes.join(', ')}>` : '';
  const ps = f.params.map((p) => `${p.mut ? 'mut ' : ''}${p.name}: ${printType(p.type)}`).join(', ');
  return `fn ${f.name}${lts}(${ps})${f.ret.tag === 'Unit' ? '' : ` -> ${printType(f.ret)}`}`;
}

/** A type without its lifetimes, as a local variable's type is shown. */
export function eraseRegions(T: OType): OType {
  return T.tag === 'Ref' ? { ...T, region: null, to: eraseRegions(T.to) } : T;
}

/** Equality of types, ignoring lifetimes (the borrow checker deals with those). */
export function sameType(a: OType, b: OType): boolean {
  if (a.tag !== b.tag) return false;
  if (a.tag === 'Atom') return a.name === (b as typeof a).name;
  if (a.tag === 'Ref') return a.mut === (b as typeof a).mut && sameType(a.to, (b as typeof a).to);
  return true;
}

/** Copy types can be used any number of times: their uses copy them. Everything else moves. */
export const isCopy = (T: OType): boolean => T.tag === 'Int' || T.tag === 'Bool' || T.tag === 'Unit' || (T.tag === 'Ref' && !T.mut);
const isRefy = (T: OType): boolean => T.tag === 'Ref';

function regionsOf(T: OType, out: string[] = []): string[] {
  if (T.tag === 'Ref') { if (T.region && !out.includes(T.region)) out.push(T.region); regionsOf(T.to, out); }
  return out;
}

// ---------- parsing ----------

export const OWN_KEYWORDS = new Set(['fn', 'extern', 'let', 'mut', 'if', 'else', 'true', 'false', 'Int', 'Bool']);

export class OwnParseError extends Error {
  constructor(message: string, readonly line: number) { super(message); }
}

interface Tok { kind: 'id' | 'num' | 'life' | 'sym' | 'eof'; text: string; line: number }
const SYMS = ['->', '&', '*', '(', ')', '{', '}', '<', '>', ',', ':', ';', '='];

function lex(src: string): Tok[] {
  const toks: Tok[] = [];
  const lines = src.split('\n');
  for (const [i, text] of lines.entries()) {
    let j = 0;
    while (j < text.length) {
      const c = text[j];
      if (/\s/.test(c)) { j++; continue; }
      if (text.startsWith('//', j) || text.startsWith('--', j)) break;
      const rest = text.slice(j);
      let m = /^[A-Za-z_][A-Za-z0-9_]*/.exec(rest);
      if (m) { toks.push({ kind: 'id', text: m[0], line: i + 1 }); j += m[0].length; continue; }
      m = /^[0-9]+/.exec(rest);
      if (m) { toks.push({ kind: 'num', text: m[0], line: i + 1 }); j += m[0].length; continue; }
      m = /^'[a-z][A-Za-z0-9_]*/.exec(rest);
      if (m) { toks.push({ kind: 'life', text: m[0], line: i + 1 }); j += m[0].length; continue; }
      const s = SYMS.find((s) => text.startsWith(s, j));
      if (!s) throw new OwnParseError(`unexpected character '${c}'`, i + 1);
      toks.push({ kind: 'sym', text: s, line: i + 1 });
      j += s.length;
    }
  }
  toks.push({ kind: 'eof', text: '', line: lines.length });
  return toks;
}

class Parser {
  i = 0;
  constructor(readonly toks: Tok[]) {}
  get peek() { return this.toks[this.i]; }
  at(text: string) { return this.peek.kind !== 'eof' && this.peek.text === text; }
  next() { return this.toks[this.i++]; }
  found() { return this.peek.kind === 'eof' ? ' at the end' : `, found '${this.peek.text}'`; }
  fail(msg: string, line = this.peek.line): never { throw new OwnParseError(msg, line); }
  expect(text: string) { if (!this.at(text)) this.fail(`expected '${text}'${this.found()}`); return this.next(); }
  ident(what = 'a name'): string {
    const t = this.peek;
    if (t.kind !== 'id' || OWN_KEYWORDS.has(t.text)) this.fail(`expected ${what}${this.found()}`);
    this.i++;
    return t.text;
  }

  type(): OType {
    const t = this.peek;
    if (this.at('&')) {
      this.next();
      const region = this.peek.kind === 'life' ? this.next().text : null;
      const mut = this.at('mut') ? (this.next(), true) : false;
      return { tag: 'Ref', mut, region, to: this.type() };
    }
    if (this.at('(')) { this.next(); this.expect(')'); return { tag: 'Unit' }; }
    if (t.kind === 'id') {
      if (t.text === 'Int') { this.next(); return { tag: 'Int' }; }
      if (t.text === 'Bool') { this.next(); return { tag: 'Bool' }; }
      if (/^[A-Z]/.test(t.text)) { this.next(); return { tag: 'Atom', name: t.text }; }
      this.fail(`expected a type, found '${t.text}' (type names start with a capital letter)`);
    }
    this.fail(`expected a type${this.found()}`);
  }

  block(): OBlock {
    const line = this.expect('{').line;
    const stmts: OStmt[] = [];
    let tail: OExpr | null = null;
    while (!this.at('}')) {
      if (this.peek.kind === 'eof') this.fail(`expected '}' to close the block of line ${line}`);
      const sline = this.peek.line;
      if (this.at('let')) {
        this.next();
        const mut = this.at('mut') ? (this.next(), true) : false;
        const name = this.ident('a variable');
        if (this.at(':')) this.fail('the Lab infers the types of local variables: write let x = …');
        this.expect('=');
        const value = this.expr();
        this.expect(';');
        stmts.push({ tag: 'Let', mut, name, value, line: sline });
        continue;
      }
      if (this.at('*') || (this.peek.kind === 'id' && this.toks[this.i + 1].text === '=')) {
        const deref = this.at('*') ? (this.next(), true) : false;
        const start = this.i;
        const name = this.ident('a variable');
        if (this.at('=')) {
          this.next();
          const value = this.expr();
          this.expect(';');
          stmts.push({ tag: 'Assign', deref, name, value, line: sline });
          continue;
        }
        this.i = start - (deref ? 1 : 0);
      }
      const e = this.expr();
      if (this.at(';')) { this.next(); stmts.push({ tag: 'Expr', expr: e, line: sline }); continue; }
      if (this.at('}')) { tail = e; break; }
      if (e.tag === 'If' || e.tag === 'Block') { stmts.push({ tag: 'Expr', expr: e, line: sline }); continue; }
      this.fail(`expected ';'${this.found()}`);
    }
    const endLine = this.expect('}').line;
    return { stmts, tail, line, endLine };
  }

  expr(): OExpr {
    const t = this.peek, line = t.line;
    if (this.at('&')) {
      this.next();
      const mut = this.at('mut') ? (this.next(), true) : false;
      const deref = this.at('*') ? (this.next(), true) : false;
      if (this.peek.kind !== 'id' || OWN_KEYWORDS.has(this.peek.text) || this.toks[this.i + 1].text === '(')
        this.fail(`the Lab can only borrow a variable: write &${mut ? 'mut ' : ''}x, after let x = …`);
      return { tag: 'Borrow', mut, place: { deref, name: this.ident() }, line };
    }
    if (this.at('*')) { this.next(); return { tag: 'Deref', arg: this.expr(), line }; }
    if (this.at('{')) return { tag: 'Block', block: this.block(), line };
    if (this.at('if')) {
      this.next();
      const cond = this.expr();
      const then = this.block();
      let els: OBlock | null = null;
      if (this.at('else')) { this.next(); els = this.block(); }
      return { tag: 'If', cond, then, else: els, line };
    }
    if (this.at('(')) { this.next(); this.expect(')'); return { tag: 'Unit', line }; }
    if (t.kind === 'num') { this.next(); return { tag: 'Int', value: Number(t.text), line }; }
    if (this.at('true') || this.at('false')) { this.next(); return { tag: 'Bool', value: t.text === 'true', line }; }
    const name = this.ident('an expression');
    if (this.at('(')) {
      this.next();
      const args: OExpr[] = [];
      while (!this.at(')')) {
        args.push(this.expr());
        if (!this.at(')')) this.expect(',');
      }
      this.next();
      return { tag: 'Call', fn: name, args, line };
    }
    return { tag: 'Var', name, line };
  }

  fn(): OFn {
    const line = this.peek.line;
    const ext = this.at('extern') ? (this.next(), true) : false;
    this.expect('fn');
    const name = this.ident('the function\'s name');
    const lifetimes: string[] = [];
    if (this.at('<')) {
      this.next();
      while (!this.at('>')) {
        if (this.peek.kind !== 'life') this.fail(`expected a lifetime like 'a${this.found()}`);
        lifetimes.push(this.next().text);
        if (!this.at('>')) this.expect(',');
      }
      this.next();
    }
    this.expect('(');
    const params: OParam[] = [];
    while (!this.at(')')) {
      const mut = this.at('mut') ? (this.next(), true) : false;
      const p = this.ident('a parameter');
      this.expect(':');
      params.push({ name: p, mut, type: this.type() });
      if (!this.at(')')) this.expect(',');
    }
    this.next();
    let ret: OType = { tag: 'Unit' };
    if (this.at('->')) { this.next(); ret = this.type(); }
    if (ext) { this.expect(';'); return { name, lifetimes, params, ret, body: null, line }; }
    if (this.at(';')) this.fail(`fn ${name} needs a body { … }, or write extern fn for a function whose body we don't see`);
    return { name, lifetimes, params, ret, body: this.block(), line };
  }

  program(): OProgram {
    const fns: OFn[] = [];
    while (this.peek.kind !== 'eof') {
      if (!this.at('fn') && !this.at('extern')) this.fail(`expected fn or extern fn${this.found()}`);
      fns.push(this.fn());
    }
    return { fns };
  }
}

export function parseOwnType(src: string): OType {
  const p = new Parser(lex(src));
  const T = p.type();
  if (p.peek.kind !== 'eof') p.fail(`unexpected '${p.peek.text}'`);
  return T;
}

export function parseOwn(src: string): OProgram { return new Parser(lex(src)).program(); }

export function tryParseOwn(src: string): { ok: true; program: OProgram } | { ok: false; error: OwnParseError } {
  try { return { ok: true, program: parseOwn(src) }; } catch (e) {
    if (e instanceof OwnParseError) return { ok: false, error: e };
    throw e;
  }
}

// ---------- signatures and lifetime elision ----------

export interface Sig {
  fn: OFn;
  /** The parameter types, with every elided lifetime named ('1, '2…). */
  params: OType[];
  ret: OType;
  /** The signature with elided lifetimes filled in, when any were elided. */
  elided?: string;
  error?: string;
}

function nameRegions(T: OType, fresh: () => string): OType {
  if (T.tag !== 'Ref') return T;
  return { ...T, region: T.region ?? fresh(), to: nameRegions(T.to, fresh) };
}

function fillRegions(T: OType, r: string): OType {
  if (T.tag !== 'Ref') return T;
  return { ...T, region: T.region ?? r, to: fillRegions(T.to, r) };
}

/**
 * Rust's elision rules, without methods: each elided lifetime of a parameter is a new one; if the
 * parameters have exactly one lifetime in all, the result's elided lifetimes are that one.
 */
export function signatureOf(f: OFn): Sig {
  let k = 0;
  const params = f.params.map((p) => nameRegions(p.type, () => `'${++k}`));
  const sig: Sig = { fn: f, params, ret: f.ret };
  for (const T of [...f.params.map((p) => p.type), f.ret]) {
    const bad = regionsOf(T).find((r) => !f.lifetimes.includes(r));
    if (bad) { sig.error = `undeclared lifetime ${bad}: declare it with fn ${f.name}<${bad}>(…)`; return sig; }
  }
  const needs = (T: OType): boolean => T.tag === 'Ref' && (!T.region || needs(T.to));
  if (needs(f.ret)) {
    const inputs = [...new Set(params.flatMap((T) => regionsOf(T)))];
    const refParams = f.params.filter((p, i) => regionsOf(params[i]).length);
    if (inputs.length === 1) sig.ret = fillRegions(f.ret, inputs[0]);
    else if (!inputs.length) { sig.error = `missing lifetime: the result is a reference, but there is no reference argument for it to borrow from`; return sig; }
    else {
      const who = refParams.map((p) => p.name);
      sig.error = `missing lifetime: the result is a reference, but the signature doesn't say whether it borrows from ${who.slice(0, -1).join(', ')} or ${who.at(-1)}. Name a lifetime: fn ${f.name}<'a>(…) with &'a on the result and on what it borrows from`;
      return sig;
    }
  }
  if (k > 0 || !sameRegions(sig.ret, f.ret)) {
    const all = [...f.lifetimes, ...Array.from({ length: k }, (_, i) => `'${i + 1}`)];
    const ps = f.params.map((p, i) => `${p.mut ? 'mut ' : ''}${p.name}: ${printType(params[i])}`).join(', ');
    sig.elided = `fn ${f.name}<${all.join(', ')}>(${ps})${f.ret.tag === 'Unit' ? '' : ` -> ${printType(sig.ret)}`}`;
  }
  return sig;
}

const sameRegions = (a: OType, b: OType): boolean =>
  a.tag !== 'Ref' || (b.tag === 'Ref' && a.region === b.region && sameRegions(a.to, b.to));

// ---------- lowering to a control-flow graph ----------

export interface OVar {
  id: number;
  name: string;
  /** The name shown: the name, with primes when it shadows an earlier variable of the same name. */
  display: string;
  type: OType;
  mut: boolean;
  temp: boolean;
  param: boolean;
  line: number;
}

export interface Loan {
  /** L1, L2… for a borrow in the body; the lifetime's name ('a) for a parameter's. */
  name: string;
  mut: boolean;
  /** The borrowed variable; null for a parameter's lifetime (a loan made by the caller). */
  place: OVar | null;
  /** How the borrow was written: &f, &mut v, or the lifetime. */
  text: string;
  line: number;
}

type Operand = { k: 'copy' | 'move'; v: OVar } | { k: 'const' };
type RValue =
  | { k: 'use'; op: Operand }
  | { k: 'call'; fn: string; args: Operand[]; flows: boolean[] }
  | { k: 'deref'; v: OVar };

type Action =
  | { op: 'nop' }
  | { op: 'param'; v: OVar; loans: Loan[] }
  | { op: 'assign'; dst: OVar; rv: RValue; init: boolean }
  | { op: 'borrow'; dst: OVar; place: OVar; mut: boolean; loan: Loan }
  | { op: 'write'; ref: OVar; src: Operand }
  | { op: 'cond'; src: Operand }
  | { op: 'dead'; v: OVar }
  | { op: 'exit'; ret: OVar | null; sig: Sig };

interface Point { id: number; row: number; action: Action; succ: number[]; line: number }

export interface Row {
  id: number;
  line: number;
  /** The statement, as shown in the timeline. */
  text: string;
  depth: number;
}

const blocky = (e: OExpr) => e.tag === 'Block' || e.tag === 'If';
/** How a statement starts, in the timeline: an if or a block gets rows of its own for what's inside. */
const headText = (e: OExpr) => e.tag === 'If' ? `if ${printExpr(e.cond)} {` : e.tag === 'Block' ? '{' : printExpr(e);

class TypeErr extends Error {
  constructor(message: string, readonly line: number) { super(message); }
}

interface Scope { vars: OVar[]; byName: Map<string, OVar> }

class Lowerer {
  points: Point[] = [];
  rows: Row[] = [];
  vars: OVar[] = [];
  loans: Loan[] = [];
  private cur: number[] = [];
  private row = -1;
  private depth = 0;
  private scopes: Scope[] = [];
  private temps = 0;
  private seen = new Map<string, number>();

  constructor(readonly sigs: Map<string, Sig>) {}

  private newRow(line: number, text: string) {
    this.row = this.rows.length;
    this.rows.push({ id: this.row, line, text, depth: this.depth });
    this.emit({ op: 'nop' }, line);
  }

  private emit(action: Action, line: number): Point {
    const p: Point = { id: this.points.length, row: this.row, action, succ: [], line };
    for (const q of this.cur) this.points[q].succ.push(p.id);
    this.points.push(p);
    this.cur = [p.id];
    return p;
  }

  private declare(name: string, type: OType, mut: boolean, line: number, opts: { temp?: boolean; param?: boolean } = {}): OVar {
    let display = name;
    if (!opts.temp) {
      const n = this.seen.get(name) ?? 0;
      this.seen.set(name, n + 1);
      display = name + '′'.repeat(n);
    }
    if (!opts.param) type = eraseRegions(type);
    const v: OVar = { id: this.vars.length, name, display, type, mut, temp: !!opts.temp, param: !!opts.param, line };
    this.vars.push(v);
    const s = this.scopes.at(-1)!;
    s.vars.push(v);
    if (!opts.temp) s.byName.set(name, v);
    return v;
  }

  private temp(type: OType, line: number) { return this.declare(`_${++this.temps}`, type, false, line, { temp: true }); }

  private lookup(name: string, line: number): OVar {
    for (let i = this.scopes.length - 1; i >= 0; i--) { const v = this.scopes[i].byName.get(name); if (v) return v; }
    if (this.sigs.has(name)) throw new TypeErr(`${name} is a function: call it with ${name}(…)`, line);
    throw new TypeErr(`unknown variable ${name}`, line);
  }

  /** Close a scope: its variables die, last declared first (dropping the owned ones). */
  private popScope(line: number) {
    const s = this.scopes.pop()!;
    // temporaries are consumed where they're used (or die at the end of their statement)
    for (const v of [...s.vars].reverse()) if (!v.temp) this.emit({ op: 'dead', v }, line);
  }

  lowerFn(f: OFn, sig: Sig) {
    this.scopes.push({ vars: [], byName: new Map() });
    this.newRow(f.line, `${printSignature(f)} {`);
    const loanOf = new Map<string, Loan>();
    for (const [i, p] of f.params.entries()) {
      const T = sig.params[i];
      const v = this.declare(p.name, T, p.mut, f.line, { param: true });
      const ls = regionsOf(T).map((r) => {
        if (!loanOf.has(r)) {
          const l: Loan = { name: r, mut: false, place: null, text: r, line: f.line };
          loanOf.set(r, l);
          this.loans.push(l);
        }
        return loanOf.get(r)!;
      });
      this.emit({ op: 'param', v, loans: ls }, f.line);
    }
    const body = f.body!;
    this.depth++;
    this.scopes.push({ vars: [], byName: new Map() });
    for (const s of body.stmts) this.stmt(s);
    let ret: OVar | null = null;
    if (body.tail) {
      this.newRow(body.tail.line, headText(body.tail));
      ret = this.declare('result', f.ret, false, body.tail.line, { temp: true });
      const T = this.into(body.tail, ret, blocky(body.tail));
      this.expectType(T, f.ret, body.tail.line, `the result of ${f.name}`);
    } else if (f.ret.tag !== 'Unit') throw new TypeErr(`${f.name} must return ${printType(f.ret)}, but its body has no final expression`, body.endLine);
    this.depth--;
    this.newRow(body.endLine, '}');
    const inner = this.scopes.pop()!;
    // the result outlives the function: it isn't dropped here
    for (const v of [...inner.vars].reverse()) if (!v.temp) this.emit({ op: 'dead', v }, body.endLine);
    this.popScope(body.endLine);
    this.emit({ op: 'exit', ret, sig }, body.endLine);
  }

  private expectType(got: OType, want: OType, line: number, what: string) {
    if (!sameType(got, want)) throw new TypeErr(`mismatched types: ${what} should be ${printType(want)}, but it is ${printType(got)}`, line);
  }

  private stmt(s: OStmt) {
    switch (s.tag) {
      case 'Let': {
        this.newRow(s.line, `let ${s.mut ? 'mut ' : ''}${s.name} = ${headText(s.value)}`);
        const tmp = this.temp({ tag: 'Unit' }, s.line);
        const T = this.into(s.value, tmp, blocky(s.value));
        // the value was computed into a temporary; now it moves into the new variable
        const v = this.declare(s.name, T, s.mut, s.line);
        tmp.type = T;
        this.emit({ op: 'assign', dst: v, rv: { k: 'use', op: { k: isCopy(T) ? 'copy' : 'move', v: tmp } }, init: true }, s.line);
        this.emit({ op: 'dead', v: tmp }, s.line);
        return;
      }
      case 'Assign': {
        this.newRow(s.line, `${s.deref ? '*' : ''}${s.name} = ${printExpr(s.value)}`);
        const x = this.lookup(s.name, s.line);
        if (s.deref) {
          if (x.type.tag !== 'Ref') throw new TypeErr(`${s.name} is not a reference: its type is ${printType(x.type)}`, s.line);
          if (!x.type.mut) throw new TypeErr(`cannot assign through *${s.name}: ${s.name} is a shared reference (${printType(x.type)}), not &mut`, s.line);
          const { op, type } = this.operand(s.value);
          this.expectType(type, x.type.to, s.line, `the new value of *${s.name}`);
          this.emit({ op: 'write', ref: x, src: op }, s.line);
        } else {
          if (!x.mut) throw new TypeErr(`cannot assign twice to ${s.name}: declare it with let mut ${s.name}`, s.line);
          const T = this.into(s.value, x, false, false);
          this.expectType(T, x.type, s.line, `the new value of ${s.name}`);
        }
        return;
      }
      case 'Expr': {
        if (s.expr.tag === 'If' || s.expr.tag === 'Block') {
          this.newRow(s.line, headText(s.expr));
          const tmp = this.temp({ tag: 'Unit' }, s.line);
          tmp.type = this.into(s.expr, tmp, true);
          this.emit({ op: 'dead', v: tmp }, s.line);
          return;
        }
        this.newRow(s.line, printExpr(s.expr));
        const tmp = this.temp({ tag: 'Unit' }, s.line);
        tmp.type = this.into(s.expr, tmp);
        this.emit({ op: 'dead', v: tmp }, s.line);
      }
    }
  }

  /** Lower e to an operand: a constant, a variable used directly, or a new temporary. */
  private operand(e: OExpr, arg?: { param: OType }): { op: Operand; type: OType } {
    if (e.tag === 'Int') return { op: { k: 'const' }, type: { tag: 'Int' } };
    if (e.tag === 'Bool') return { op: { k: 'const' }, type: { tag: 'Bool' } };
    if (e.tag === 'Unit') return { op: { k: 'const' }, type: { tag: 'Unit' } };
    if (e.tag === 'Var') {
      const v = this.lookup(e.name, e.line);
      // passing a &mut reference to a function reborrows it, as Rust does: the call gets a new
      // &mut that borrows v for as long as the call's result needs it, and v stays usable after
      if (arg && v.type.tag === 'Ref' && v.type.mut && arg.param.tag === 'Ref' && arg.param.mut) {
        const t = this.temp(v.type, e.line);
        this.borrow(t, v, true, `&mut *${v.name}`, e.line);
        return { op: { k: 'move', v: t }, type: v.type };
      }
      return { op: { k: isCopy(v.type) ? 'copy' : 'move', v }, type: v.type };
    }
    const t = this.temp({ tag: 'Unit' }, e.line);
    t.type = this.into(e, t);
    return { op: { k: isCopy(t.type) ? 'copy' : 'move', v: t }, type: t.type };
  }

  private borrow(dst: OVar, place: OVar, mut: boolean, text: string, line: number) {
    const loan: Loan = { name: `L${this.loans.filter((l) => l.place).length + 1}`, mut, place, text, line };
    this.loans.push(loan);
    this.emit({ op: 'borrow', dst, place, mut, loan }, line);
  }

  /**
   * Lower e so that its value ends up in dst. `rows`: e is the value of a let or a statement whose
   * blocks get rows of their own. `init`: dst is a new variable (false for an assignment x = e).
   */
  private into(e: OExpr, dst: OVar, rows = false, init = true): OType {
    const assign = (rv: RValue) => this.emit({ op: 'assign', dst, rv, init }, e.line);
    switch (e.tag) {
      case 'Int': case 'Bool': case 'Unit': case 'Var': {
        const { op, type } = this.operand(e);
        assign({ k: 'use', op });
        return type;
      }
      case 'Borrow': {
        const x = this.lookup(e.place.name, e.line);
        let T: OType;
        if (e.place.deref) {
          if (x.type.tag !== 'Ref') throw new TypeErr(`${x.name} is not a reference: its type is ${printType(x.type)}`, e.line);
          if (e.mut && !x.type.mut) throw new TypeErr(`cannot borrow *${x.name} as mutable: ${x.name} is a shared reference (${printType(x.type)})`, e.line);
          T = { tag: 'Ref', mut: e.mut, region: null, to: x.type.to };
        } else {
          if (e.mut && !x.mut) throw new TypeErr(`cannot borrow ${x.name} as mutable: declare it with let mut ${x.name}`, e.line);
          T = { tag: 'Ref', mut: e.mut, region: null, to: x.type };
        }
        if (!init) this.checkAssignable(dst, T, e.line);
        if (init) dst.type = T;
        this.borrow(dst, x, e.mut, printExpr(e), e.line);
        return T;
      }
      case 'Deref': {
        const { op, type } = this.operand(e.arg);
        if (type.tag !== 'Ref') throw new TypeErr(`${printExpr(e.arg)} is not a reference: its type is ${printType(type)}`, e.line);
        if (!isCopy(type.to)) throw new TypeErr(`cannot move out of ${printExpr(e)}: ${printType(type.to)} is not Copy, and a reference only lends its value`, e.line);
        if (op.k === 'const') throw new TypeErr('cannot dereference a constant', e.line);
        assign({ k: 'deref', v: op.v });
        return type.to;
      }
      case 'Call': {
        const sig = this.sigs.get(e.fn);
        if (!sig) {
          for (let i = this.scopes.length - 1; i >= 0; i--) if (this.scopes[i].byName.has(e.fn)) throw new TypeErr(`${e.fn} is a variable, not a function`, e.line);
          throw new TypeErr(`unknown function ${e.fn}`, e.line);
        }
        if (sig.error) throw new TypeErr(`${e.fn} has an invalid signature, above`, e.line);
        const f = sig.fn;
        if (e.args.length !== f.params.length) throw new TypeErr(`${e.fn} takes ${f.params.length} argument${f.params.length === 1 ? '' : 's'}, but ${e.args.length} ${e.args.length === 1 ? 'is' : 'are'} given`, e.line);
        const out = regionsOf(sig.ret);
        const args: Operand[] = [], flows: boolean[] = [];
        for (const [i, a] of e.args.entries()) {
          const { op, type } = this.operand(a, { param: sig.params[i] });
          if (!sameType(type, sig.params[i])) throw new TypeErr(`mismatched types: argument ${f.params[i].name} of ${e.fn} should be ${printType(f.params[i].type)}, but it is ${printType(type)}`, a.line);
          args.push(op);
          // the result may hold the loans of the arguments that share a lifetime with it
          flows.push(regionsOf(sig.params[i]).some((r) => out.includes(r)));
        }
        assign({ k: 'call', fn: e.fn, args, flows });
        return sig.ret;
      }
      case 'Block': {
        if (!rows) return this.blockInto(e.block, dst, false);
        this.depth++;
        const T = this.blockInto(e.block, dst, true);
        this.depth--;
        return T;
      }
      case 'If': {
        const { op, type } = this.operand(e.cond);
        if (type.tag !== 'Bool') throw new TypeErr(`the condition of an if must be a Bool, not ${printType(type)}`, e.cond.line);
        this.emit({ op: 'cond', src: op }, e.line);
        const fork = this.cur;
        if (rows) this.depth++;
        const T1 = this.blockInto(e.then, dst, rows);
        const end1 = this.cur;
        this.cur = fork;
        let T2: OType = { tag: 'Unit' };
        if (e.else) {
          if (rows) { this.depth--; this.newRow(e.else.line, '} else {'); this.depth++; }
          T2 = this.blockInto(e.else, dst, rows);
          if (rows) { this.depth--; this.newRow(e.else.endLine, '}'); }
        } else {
          // no else: the other path does nothing
          if (rows) { this.depth--; this.newRow(e.then.endLine, '}'); }
          this.emit({ op: 'assign', dst, rv: { k: 'use', op: { k: 'const' } }, init }, e.line);
        }
        this.cur = [...end1, ...this.cur];
        this.emit({ op: 'nop' }, e.line);
        if (!sameType(T1, T2)) throw new TypeErr(`the branches of the if have different types: ${printType(T1)} and ${printType(T2)}`, e.line);
        return T1;
      }
    }
  }

  private checkAssignable(dst: OVar, T: OType, line: number) {
    this.expectType(T, dst.type, line, `the new value of ${dst.name}`);
  }

  private blockInto(b: OBlock, dst: OVar, rows: boolean): OType {
    this.scopes.push({ vars: [], byName: new Map() });
    if (!rows && b.stmts.length) throw new TypeErr('the Lab only allows blocks with statements as the value of a let, an if, or a statement', b.line);
    for (const s of b.stmts) this.stmt(s);
    let T: OType = { tag: 'Unit' };
    if (b.tail) {
      if (rows) this.newRow(b.tail.line, headText(b.tail));
      T = this.into(b.tail, dst, rows && blocky(b.tail));
    } else this.emit({ op: 'assign', dst, rv: { k: 'use', op: { k: 'const' } }, init: true }, b.endLine);
    if (rows && this.scopes.at(-1)!.vars.some((v) => !v.temp)) {
      this.depth--;
      this.newRow(b.endLine, '}');
      this.depth++;
    }
    this.popScope(b.endLine);
    return T;
  }
}

// ---------- the analysis ----------

type Moved = { state: 'no' | 'yes' | 'maybe'; line: number };
interface State {
  live: Set<OVar>;          // declared and in scope
  moved: Map<OVar, Moved>;
  held: Map<OVar, Set<Loan>>;
}

const copyState = (s: State): State => ({ live: new Set(s.live), moved: new Map(s.moved), held: new Map([...s.held].map(([k, v]) => [k, new Set(v)])) });

function join(a: State | undefined, b: State): State {
  if (!a) return copyState(b);
  const out = copyState(a);
  for (const v of b.live) out.live.add(v);
  for (const [v, m] of b.moved) {
    const o = out.moved.get(v);
    if (!o) out.moved.set(v, m);
    else if (o.state !== m.state) out.moved.set(v, { state: 'maybe', line: o.state === 'no' ? m.line : o.line });
  }
  for (const [v, ls] of b.held) out.held.set(v, new Set([...(out.held.get(v) ?? []), ...ls]));
  return out;
}

/** What a point does to each variable it touches. */
type Access = 'read' | 'move' | 'write' | 'borrow' | 'borrow-mut' | 'write-through' | 'dead';

function accesses(a: Action): [OVar, Access][] {
  const op = (o: Operand): [OVar, Access][] => o.k === 'const' ? [] : [[o.v, o.k === 'copy' ? 'read' : 'move']];
  switch (a.op) {
    case 'nop': case 'param': return [];
    case 'assign': {
      const rv = a.rv;
      const uses = rv.k === 'use' ? op(rv.op) : rv.k === 'call' ? rv.args.flatMap(op) : [[rv.v, 'read'] as [OVar, Access]];
      return a.init ? uses : [...uses, [a.dst, 'write']];
    }
    case 'borrow': return [[a.place, a.mut ? 'borrow-mut' : 'borrow']];
    case 'write': return [...op(a.src), [a.ref, 'write-through']];
    case 'cond': return op(a.src);
    case 'dead': return [[a.v, 'dead']];
    case 'exit': return a.ret ? [[a.ret, 'read']] : [];
  }
}

const isUse = (k: Access) => k !== 'write' && k !== 'dead';

export interface RowView {
  row: Row;
  /** What happens in this row: borrows, moves, copies, drops. */
  events: string[];
  errors: string[];
  /** Each variable's state after this row (the key is the variable's id); absent: not in scope. */
  vars: Map<number, { text: string; live: boolean }>;
  /** The loans live during this row (body loans only). */
  loans: Set<string>;
  /** The loans an error of this row is about. */
  errorLoans: Set<string>;
}

export interface FnResult {
  fn: OFn;
  sig: Sig;
  extern: boolean;
  ok: boolean;
  errors: { line: number; message: string }[];
  /** The timeline: one row per statement, and the variables and loans it shows. */
  rows: RowView[];
  vars: OVar[];
  loans: Loan[];
}

function analyze(l: Lowerer, sig: Sig): Omit<FnResult, 'fn' | 'sig' | 'extern'> {
  const P = l.points;
  const preds: number[][] = P.map(() => []);
  for (const p of P) for (const s of p.succ) preds[s].push(p.id);

  // liveness, backward: a variable is live after a point if some path uses it before redefining it
  const liveIn: Set<OVar>[] = P.map(() => new Set()), liveOut: Set<OVar>[] = P.map(() => new Set());
  for (let changed = true; changed;) {
    changed = false;
    for (let i = P.length - 1; i >= 0; i--) {
      const out = new Set<OVar>();
      for (const s of P[i].succ) for (const v of liveIn[s]) out.add(v);
      const inn = new Set(out);
      const a = P[i].action;
      if (a.op === 'assign' || a.op === 'borrow') inn.delete(a.dst);
      if (a.op === 'param') inn.delete(a.v);
      for (const [v, k] of accesses(a)) if (isUse(k)) inn.add(v);
      if (out.size !== liveOut[i].size || inn.size !== liveIn[i].size) changed = true;
      liveOut[i] = out;
      liveIn[i] = inn;
    }
  }

  // the state of each variable, forward (the graph has no loops: one pass in order suffices)
  const before: (State | undefined)[] = P.map(() => undefined), after: State[] = [];
  before[0] = { live: new Set(), moved: new Map(), held: new Map() };
  for (const p of P) {
    const s = copyState(before[p.id]!);
    const a = p.action;
    const take = (o: Operand): Set<Loan> => {
      if (o.k === 'const') return new Set();
      if (o.k === 'move' && !isCopy(o.v.type)) s.moved.set(o.v, { state: 'yes', line: p.line });
      return new Set(s.held.get(o.v) ?? []);
    };
    switch (a.op) {
      case 'param': s.live.add(a.v); s.moved.set(a.v, { state: 'no', line: 0 }); s.held.set(a.v, new Set(a.loans)); break;
      case 'assign': {
        let held: Set<Loan>;
        if (a.rv.k === 'use') held = take(a.rv.op);
        else if (a.rv.k === 'call') {
          held = new Set();
          const rv = a.rv;
          rv.args.forEach((o, i) => { const ls = take(o); if (rv.flows[i]) for (const x of ls) held.add(x); });
        } else held = isRefy(a.dst.type) ? new Set(s.held.get(a.rv.v) ?? []) : new Set();
        s.live.add(a.dst);
        s.moved.set(a.dst, { state: 'no', line: 0 });
        s.held.set(a.dst, held);
        break;
      }
      case 'borrow':
        s.live.add(a.dst);
        s.moved.set(a.dst, { state: 'no', line: 0 });
        s.held.set(a.dst, new Set([a.loan, ...(s.held.get(a.place) ?? [])]));
        break;
      case 'write': take(a.src); break;
      case 'cond': take(a.src); break;
      case 'dead': s.live.delete(a.v); s.held.delete(a.v); break;
      case 'nop': case 'exit': break;
    }
    after[p.id] = s;
    for (const q of p.succ) before[q] = join(before[q], s);
  }

  /** The loans live at a point: those held, after it, by a variable that's live after it, except the one it creates. */
  const liveLoans = (i: number): Set<Loan> => {
    const out = new Set<Loan>();
    for (const v of liveOut[i]) for (const x of after[i].held.get(v) ?? []) out.add(x);
    const a = P[i].action;
    if (a.op === 'borrow') out.delete(a.loan);
    return out;
  };

  /** Where a loan is next needed after point i: the first later use of a live variable holding it. */
  const nextUse = (i: number, loan: Loan): string => {
    const holders = [...liveOut[i]].filter((v) => after[i].held.get(v)?.has(loan));
    const seen = new Set<number>();
    const queue = [...P[i].succ];
    while (queue.length) {
      const j = queue.shift()!;
      if (seen.has(j)) continue;
      seen.add(j);
      const a = P[j].action;
      if (a.op === 'exit' && a.ret && holders.includes(a.ret)) return 'returned by the function';
      // a use that only passes the reference on to another variable: follow that variable instead
      if (a.op === 'assign' && a.rv.k === 'use' && a.rv.op.k !== 'const' && holders.includes(a.rv.op.v)) { holders.push(a.dst); queue.push(...P[j].succ); continue; }
      if (accesses(a).some(([v, k]) => isUse(k) && holders.includes(v))) return `used later, on line ${P[j].line}`;
      queue.push(...P[j].succ);
    }
    return 'used later';
  };

  const rowErrors = new Map<number, string[]>(), rowErrLoans = new Map<number, Set<string>>();
  const errors: { line: number; message: string }[] = [];
  const report = (i: number, message: string, loans: Loan[] = []) => {
    const r = P[i].row;
    if (!rowErrors.has(r)) rowErrors.set(r, []);
    if (rowErrors.get(r)!.includes(message)) return;
    rowErrors.get(r)!.push(message);
    for (const x of loans) { if (!rowErrLoans.has(r)) rowErrLoans.set(r, new Set()); rowErrLoans.get(r)!.add(x.name); }
    errors.push({ line: P[i].line, message });
  };
  const who = (v: OVar) => v.temp ? 'a temporary' : v.display;

  for (const p of P) {
    const s = before[p.id]!;
    const a = p.action;
    for (const [v, k] of accesses(a)) {
      // use after move
      const m = s.moved.get(v);
      if (m && m.state !== 'no' && k !== 'write' && k !== 'dead') {
        const what = k === 'move' ? 'use' : k === 'read' ? 'use' : k === 'write-through' ? 'assign through' : 'borrow';
        report(p.id, m.state === 'yes'
          ? `cannot ${what} ${who(v)}: it was moved on line ${m.line}`
          : `cannot ${what} ${who(v)}: it may have been moved on line ${m.line}, in one branch of an if`);
        continue;
      }
      // conflicts with live loans of v
      const ls = [...liveLoans(p.id)].filter((x) => x.place === v);
      const bad = ls.filter((x) => k === 'read' || k === 'borrow' ? x.mut : true);
      if (!bad.length) continue;
      const x = bad[0];
      const lent = `${x.name}, ${x.text} on line ${x.line}, is ${nextUse(p.id, x)}`;
      const name = who(v);
      if (k === 'dead') {
        if (nextUse(p.id, x) === 'returned by the function')
          report(p.id, `cannot return a reference to ${name}: ${name} is a local variable, dropped when the function returns (${x.name}, ${x.text} on line ${x.line})`, [x]);
        else report(p.id, `${name} does not live long enough: it goes out of scope here, but it is still borrowed: ${lent}`, [x]);
      } else if (k === 'read') report(p.id, `cannot use ${name} while it is mutably borrowed: ${lent}`, [x]);
      else if (k === 'move') report(p.id, `cannot move ${name} while it is borrowed: ${lent}`, [x]);
      else if (k === 'write') report(p.id, `cannot assign to ${name} while it is borrowed: ${lent}`, [x]);
      else if (k === 'write-through') report(p.id, `cannot assign through ${name} while it is borrowed: ${lent}`, [x]);
      else if (k === 'borrow') report(p.id, `cannot borrow ${name} as shared, because it is also borrowed as mutable: ${lent}`, [x]);
      else report(p.id, x.mut
        ? `cannot borrow ${name} as mutable more than once at a time: ${lent}`
        : `cannot borrow ${name} as mutable, because it is also borrowed as shared: ${lent}`, [x]);
    }
    // the result may only hold the loans of the lifetimes its type names
    if (a.op === 'exit' && a.ret) {
      const allowed = regionsOf(a.sig.ret);
      for (const x of after[p.id].held.get(a.ret) ?? []) {
        if (x.place || allowed.includes(x.name)) continue;
        const from = a.sig.fn.params.filter((_, i) => regionsOf(a.sig.params[i]).includes(x.name)).map((q) => q.name).join(' or ');
        report(p.id, allowed.length
          ? `the result may borrow from ${from}, whose lifetime is ${x.name}, but the signature says it lives for ${allowed.join(' and ')}`
          : `the result may borrow from ${from}, but its type is not a reference with a lifetime`);
      }
    }
  }

  // the timeline
  const shown = l.vars.filter((v) => !v.temp);
  const local = l.loans.filter((x) => x.place);
  const rows: RowView[] = l.rows.map((row) => {
    const pts = P.filter((p) => p.row === row.id);
    const last = pts.at(-1)!;
    const s = after[last.id] ?? before[last.id]!;
    const events: string[] = [];
    const loans = new Set<string>();
    for (const p of pts) {
      for (const x of liveLoans(p.id)) if (x.place) loans.add(x.name);
      const a = p.action;
      const opEv = (o: Operand) => { if (o.k !== 'const' && !o.v.temp) events.push(`${o.k === 'move' && !isCopy(o.v.type) ? 'move' : 'copy'} ${o.v.display}`); };
      switch (a.op) {
        case 'borrow': loans.add(a.loan.name); events.push(`${a.loan.name} = ${a.loan.text}`); break;
        case 'assign':
          if (a.rv.k === 'use') opEv(a.rv.op); else if (a.rv.k === 'call') a.rv.args.forEach(opEv); else if (!a.rv.v.temp) events.push(`read *${a.rv.v.display}`);
          if (!a.init) events.push(isCopy(a.dst.type) || before[p.id]!.moved.get(a.dst)?.state === 'yes' ? `${a.dst.display} gets a new value` : `drop the old ${a.dst.display}`);
          break;
        case 'write': opEv(a.src); events.push(isCopy((a.ref.type as { to: OType }).to) ? `write *${a.ref.display}` : `drop the old *${a.ref.display}, write *${a.ref.display}`); break;
        case 'cond': opEv(a.src); break;
        case 'dead': {
          if (a.v.temp) {
            const m = before[p.id]!.moved.get(a.v);
            if (!isCopy(a.v.type) && m?.state === 'no' && a.v.name !== 'result') events.push('drop the unused result');
            break;
          }
          const m = before[p.id]!.moved.get(a.v);
          if (isCopy(a.v.type) || a.v.type.tag === 'Ref' || m?.state === 'yes') events.push(`${a.v.display} goes out of scope`);
          else if (m?.state === 'maybe') events.push(`drop ${a.v.display} if it wasn't moved`);
          else events.push(`drop ${a.v.display}`);
          break;
        }
        default: break;
      }
    }
    const liveAfter = new Set<Loan>();
    for (const v of liveOut[last.id]) for (const x of s.held.get(v) ?? []) liveAfter.add(x);
    const vars = new Map<number, { text: string; live: boolean }>();
    for (const v of shown) {
      if (!s.live.has(v)) continue;
      const m = s.moved.get(v)!;
      const live = liveOut[last.id].has(v);
      let text: string;
      if (m.state === 'yes') text = 'moved';
      else if (m.state === 'maybe') text = 'maybe moved';
      else if (v.type.tag === 'Ref') {
        const hs = l.loans.filter((x) => s.held.get(v)?.has(x)).map((x) => x.name);
        text = `→ ${hs.join(', ') || '?'}`;
      } else {
        const on = local.filter((x) => x.place === v && liveAfter.has(x));
        text = !on.length ? 'owned' : on.some((x) => x.mut) ? `mut. borrowed by ${on.map((x) => x.name).join(', ')}` : `borrowed by ${on.map((x) => x.name).join(', ')}`;
      }
      vars.set(v.id, { text, live: live || v.type.tag !== 'Ref' || m.state !== 'no' });
    }
    return { row, events, errors: rowErrors.get(row.id) ?? [], vars, loans, errorLoans: rowErrLoans.get(row.id) ?? new Set() };
  });
  void sig;
  return { ok: !errors.length, errors, rows, vars: shown, loans: local };
}

/** Check every function of a program. */
export function checkOwn(prog: OProgram): FnResult[] {
  const sigs = new Map<string, Sig>();
  const out: FnResult[] = [];
  const dup = new Set<string>();
  for (const f of prog.fns) { if (sigs.has(f.name)) dup.add(f.name); sigs.set(f.name, signatureOf(f)); }
  for (const f of prog.fns) {
    const sig = signatureOf(f);
    const base = { fn: f, sig, extern: !f.body, rows: [] as RowView[], vars: [] as OVar[], loans: [] as Loan[] };
    const names = f.params.map((p) => p.name);
    const twice = names.find((n, i) => names.indexOf(n) !== i);
    const err = dup.has(f.name) ? `${f.name} is defined twice` : twice ? `two parameters are named ${twice}` : sig.error;
    if (err) { out.push({ ...base, ok: false, errors: [{ line: f.line, message: err }] }); continue; }
    if (!f.body) { out.push({ ...base, ok: true, errors: [] }); continue; }
    const l = new Lowerer(sigs);
    try { l.lowerFn(f, sig); } catch (e) {
      if (e instanceof TypeErr) { out.push({ ...base, ok: false, errors: [{ line: e.line, message: e.message }] }); continue; }
      throw e;
    }
    out.push({ ...base, ...analyze(l, sig) });
  }
  return out;
}

export function checkOwnSource(src: string) { return checkOwn(parseOwn(src)); }

/** A timeline as text, one line per row (for tests and the chapter): statement | events | states | live loans. */
export function timelineText(r: FnResult): string[] {
  return r.rows.map((rv) => {
    const st = r.vars.filter((v) => rv.vars.has(v.id)).map((v) => { const c = rv.vars.get(v.id)!; return `${v.display}: ${c.text}${c.live ? '' : ' (dead)'}`; }).join('; ');
    const ls = r.loans.filter((x) => rv.loans.has(x.name)).map((x) => x.name).join(' ');
    return `${'  '.repeat(rv.row.depth)}${rv.row.text} | ${rv.events.join(', ')} | ${st} | ${ls}${rv.errors.length ? ` | ✗ ${rv.errors.join(' / ')}` : ''}`;
  });
}
