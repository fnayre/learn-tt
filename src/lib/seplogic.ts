// Separation logic (chapter 26): a small imperative language with a heap (cells with fields,
// allocation, deallocation, procedures), annotated with assertions of separation logic: points-to
// facts p |-> v, list segments, the separating conjunction *, and pure facts. The verifier runs each
// procedure *symbolically*, forward, on symbolic heaps (Smallfoot style): every statement may only
// touch cells that the current assertion owns, a procedure call takes the callee's precondition out
// of the current heap and leaves the rest untouched (the frame rule), and at the end, the heap must
// match the postcondition exactly, with nothing left over (no leaks). Pure facts are decided by
// equality reasoning and, for arithmetic, by the prover of chapter 25.

import { type CmpOp, type Expr, type Formula, decide } from './hoare';

export type { Expr, Formula };

// ---------- Syntax ----------

/** A field of a cell: its name ('' for the only field of a cell written p |-> v) and its value (null: _, any value). */
export interface Field { f: string; e: Expr | null }

/** A spatial atom: a cell, or a list segment from `from` to `to` (list(x) is lseg(x, null)). */
export type Atom =
  | { k: 'pt'; addr: Expr; fields: Field[] }
  | { k: 'lseg'; from: Expr; to: Expr };

/** An assertion: pure facts, and spatial atoms joined by *. */
export interface Assertion { pure: Formula[]; heap: Atom[]; line: number }

export type Stmt =
  | { k: 'assign'; x: string; e: Expr; line: number }
  | { k: 'load'; x: string; p: string; f: string; line: number }
  | { k: 'store'; p: string; f: string; e: Expr; line: number }
  | { k: 'alloc'; x: string; fields: { f: string; e: Expr }[]; line: number }
  | { k: 'free'; p: string; line: number }
  | { k: 'skip'; line: number }
  | { k: 'assert'; a: Assertion; line: number }
  | { k: 'call'; x?: string; f: string; args: Expr[]; line: number }
  | { k: 'if'; c: Formula; then: Stmt[]; else: Stmt[]; line: number; elseLine?: number; endLine: number }
  | { k: 'while'; c: Formula; inv: Assertion; body: Stmt[]; line: number; endLine: number };

export interface SProc {
  name: string; params: string[]; ret?: string;
  requires: Assertion; ensures: Assertion;
  body: Stmt[]; line: number; endLine: number;
}
export interface SProgram { procs: SProc[] }

export class SepError extends Error {
  constructor(message: string, readonly line: number) { super(message); }
}

export const SEP_KEYWORDS = new Set(['proc', 'returns', 'requires', 'ensures', 'invariant', 'while', 'if', 'else', 'assert', 'skip', 'true', 'false', 'null', 'new', 'free', 'emp', 'list', 'lseg']);

/** The fields of a list cell, in the order they are printed. */
export const LIST_FIELDS = ['val', 'next'];

const NULL: Expr = { k: 'var', x: 'null' };
const v = (x: string): Expr => ({ k: 'var', x });

// ---------- Lexer and parser ----------

interface Tok { t: 'id' | 'num' | 'op' | 'eof'; v: string; line: number }
const OPS = ['|->', '↦', ':=', '==', '!=', '<=', '>=', '&&', '||', '<', '>', '+', '-', '*', '(', ')', '{', '}', ';', ',', '!', '.', ':'];

function lex(src: string): Tok[] {
  const toks: Tok[] = [];
  let line = 1, i = 0;
  while (i < src.length) {
    const c = src[i];
    if (c === '\n') { line++; i++; continue; }
    if (/\s/.test(c)) { i++; continue; }
    if (src.startsWith('//', i)) { while (i < src.length && src[i] !== '\n') i++; continue; }
    const id = /^[A-Za-z_][A-Za-z0-9_]*/.exec(src.slice(i, i + 64));
    if (id) { toks.push({ t: 'id', v: id[0], line }); i += id[0].length; continue; }
    const num = /^[0-9]+/.exec(src.slice(i, i + 32));
    if (num) { toks.push({ t: 'num', v: num[0], line }); i += num[0].length; continue; }
    const op = OPS.find((o) => src.startsWith(o, i));
    if (op) { toks.push({ t: 'op', v: op === '↦' ? '|->' : op, line }); i += op.length; continue; }
    if (c === '=') throw new SepError('unexpected =: write := to assign, and == to compare', line);
    throw new SepError(`unexpected character ${c}`, line);
  }
  toks.push({ t: 'eof', v: 'end of input', line });
  return toks;
}

const CMP = new Set(['==', '!=', '<', '<=', '>', '>=']);

class Parser {
  private i = 0;
  constructor(private toks: Tok[]) {}

  private peek(o = 0) { return this.toks[Math.min(this.i + o, this.toks.length - 1)]; }
  private next() { return this.toks[this.i++]; }
  private is(x: string, o = 0) { const t = this.peek(o); return (t.t === 'op' || t.t === 'id') && t.v === x; }
  private eat(x: string) { if (this.is(x)) { this.i++; return true; } return false; }
  private expect(x: string, what = x) {
    const t = this.peek();
    if (!this.eat(x)) throw new SepError(`expected ${what}, found ${t.v}`, t.line);
    return t;
  }
  private isIdent(o = 0) { const t = this.peek(o); return t.t === 'id' && !SEP_KEYWORDS.has(t.v) && t.v !== '_'; }
  private ident(what: string) {
    const t = this.peek();
    if (!this.isIdent()) throw new SepError(`expected ${what}, found ${t.v}`, t.line);
    this.i++;
    return t.v;
  }

  program(): SProgram {
    const procs: SProc[] = [];
    while (this.peek().t !== 'eof') procs.push(this.proc());
    const byName = new Map<string, SProc>();
    for (const p of procs) {
      if (byName.has(p.name)) throw new SepError(`a procedure named ${p.name} is already defined`, p.line);
      byName.set(p.name, p);
    }
    for (const p of procs) checkProc(p, byName);
    return { procs };
  }

  private proc(): SProc {
    const line = this.expect('proc', 'proc').line;
    const name = this.ident('a procedure name');
    this.expect('(');
    const params: string[] = [];
    if (!this.is(')')) {
      do {
        const x = this.ident('a parameter');
        if (params.includes(x)) throw new SepError(`parameter ${x} appears twice`, this.peek(-1).line);
        params.push(x);
      } while (this.eat(','));
    }
    this.expect(')');
    let ret: string | undefined;
    if (this.eat('returns')) {
      ret = this.ident('the name of the result');
      if (params.includes(ret)) throw new SepError(`the result ${ret} can't also be a parameter`, this.peek(-1).line);
    }
    const reqs: Assertion[] = [], enss: Assertion[] = [];
    for (;;) {
      const t = this.peek();
      if (this.eat('requires')) { reqs.push(this.assertion(t.line)); continue; }
      if (this.eat('ensures')) { enss.push(this.assertion(t.line)); continue; }
      break;
    }
    const { stmts, endLine } = this.block();
    return { name, params, ...(ret ? { ret } : {}), requires: joinAll(reqs, line), ensures: joinAll(enss, line), body: stmts, line, endLine };
  }

  private block(): { stmts: Stmt[]; endLine: number } {
    this.expect('{', '{');
    const stmts: Stmt[] = [];
    while (!this.is('}')) {
      if (this.peek().t === 'eof') throw new SepError('missing }', this.peek().line);
      stmts.push(this.stmt());
    }
    const endLine = this.next().line;
    return { stmts, endLine };
  }

  private semi(what: string) { this.expect(';', `; at the end of ${what}`); }

  private stmt(): Stmt {
    const t = this.peek();
    const line = t.line;
    if (this.eat('skip')) { this.semi('skip'); return { k: 'skip', line }; }
    if (this.eat('assert')) { const a = this.assertion(line); this.semi('the assertion'); return { k: 'assert', a, line }; }
    if (this.eat('free')) {
      const p = this.ident('a variable after free');
      this.semi('free');
      return { k: 'free', p, line };
    }
    if (this.eat('if')) return this.ifRest(line);
    if (this.eat('while')) {
      const c = this.cond();
      const invs: Assertion[] = [];
      while (this.is('invariant')) { const l = this.next().line; invs.push(this.assertion(l)); }
      if (!invs.length) throw new SepError('a loop needs an invariant: while c invariant … { … }', line);
      const { stmts, endLine } = this.block();
      return { k: 'while', c, inv: joinAll(invs, invs[0].line), body: stmts, line, endLine };
    }
    if (this.eat('*')) {
      const p = this.ident('a variable after *');
      this.expect(':=', ':= (only *p := e can write through a pointer)');
      const e = this.expr();
      this.semi('the assignment');
      return { k: 'store', p, f: '', e, line };
    }
    if (this.isIdent()) {
      const x = this.next().v;
      if (this.is('(')) {
        const args = this.args();
        this.semi('the call');
        return { k: 'call', f: x, args, line };
      }
      if (this.eat('.')) {
        const f = this.ident('a field name');
        this.expect(':=');
        const e = this.expr();
        this.semi('the assignment');
        return { k: 'store', p: x, f, e, line };
      }
      if (!this.eat(':=')) throw new SepError(`expected := after ${x}`, this.peek().line);
      // x := *p, x := p.f, x := new …, x := f(args), or x := e.
      if (this.eat('*')) {
        const p = this.ident('a variable after *');
        this.semi('the assignment');
        return { k: 'load', x, p, f: '', line };
      }
      if (this.eat('new')) {
        const fields: { f: string; e: Expr }[] = [];
        if (this.eat('(')) {
          fields.push({ f: '', e: this.expr() });
          this.expect(')');
        } else {
          this.expect('{', '( or { after new');
          if (!this.is('}')) {
            do {
              const fl = this.peek().line;
              const f = this.ident('a field name');
              if (fields.some((g) => g.f === f)) throw new SepError(`field ${f} appears twice`, fl);
              this.expect(':');
              fields.push({ f, e: this.expr() });
            } while (this.eat(','));
          }
          this.expect('}');
          if (!fields.length) throw new SepError('a cell needs at least one field', line);
        }
        this.semi('the allocation');
        return { k: 'alloc', x, fields, line };
      }
      if (this.isIdent() && this.is('.', 1)) {
        const p = this.next().v;
        this.next();
        const f = this.ident('a field name');
        if (!this.is(';')) throw new SepError(`reading ${p}.${f} must be a statement of its own: x := ${p}.${f}; then use x`, this.peek().line);
        this.semi('the assignment');
        return { k: 'load', x, p, f, line };
      }
      if (this.isIdent() && this.is('(', 1)) {
        const f = this.next().v;
        const args = this.args();
        this.semi('the call');
        return { k: 'call', x, f, args, line };
      }
      const e = this.expr();
      if (this.is('*')) throw new SepError('this language has no multiplication: * is for pointers and for separating assertions', this.peek().line);
      this.semi('the assignment');
      return { k: 'assign', x, e, line };
    }
    throw new SepError(`expected a statement, found ${t.v}`, line);
  }

  private args(): Expr[] {
    this.expect('(');
    const args: Expr[] = [];
    if (!this.is(')')) do args.push(this.expr()); while (this.eat(','));
    this.expect(')');
    return args;
  }

  private ifRest(line: number): Stmt {
    const c = this.cond();
    const th = this.block();
    let els: Stmt[] = [], elseLine: number | undefined, endLine = th.endLine;
    const e = this.peek();
    if (this.eat('else')) {
      elseLine = e.line;
      if (this.is('if')) {
        const t = this.next();
        const inner = this.ifRest(t.line);
        els = [inner];
        endLine = (inner as { endLine: number }).endLine;
      } else {
        const b = this.block();
        els = b.stmts;
        endLine = b.endLine;
      }
    }
    return { k: 'if', c, then: th.stmts, else: els, line, ...(elseLine !== undefined ? { elseLine } : {}), endLine };
  }

  /** A condition of if or while: a pure formula, which can't read the heap. */
  private cond(): Formula {
    const t = this.peek();
    if (this.is('*') || (this.isIdent() && this.is('.', 1))) throw new SepError('a condition can\'t read the heap: read the cell into a variable first, as in t := p.next;', t.line);
    return this.formula();
  }

  // Assertions: items joined by *. An item is emp, list(e), lseg(e, e), e |-> value, or a pure formula.
  assertion(line: number): Assertion {
    const a: Assertion = { pure: [], heap: [], line };
    do this.item(a); while (this.eat('*'));
    return a;
  }
  private item(a: Assertion) {
    const t = this.peek();
    if (this.eat('emp')) return;
    if (this.eat('list')) {
      this.expect('(');
      const e = this.expr();
      this.expect(')');
      a.heap.push({ k: 'lseg', from: e, to: NULL });
      return;
    }
    if (this.eat('lseg')) {
      this.expect('(');
      const x = this.expr();
      this.expect(',');
      const y = this.expr();
      this.expect(')');
      a.heap.push({ k: 'lseg', from: x, to: y });
      return;
    }
    const save = this.i;
    if (!this.is('(') && !this.is('!') && !this.is('true') && !this.is('false')) {
      const e = this.expr();
      if (this.eat('|->')) {
        a.heap.push({ k: 'pt', addr: e, fields: this.ptValue() });
        return;
      }
      this.i = save;
    }
    void t;
    a.pure.push(this.formula());
  }
  private ptValue(): Field[] {
    if (this.eat('{')) {
      const fields: Field[] = [];
      if (!this.is('}')) {
        do {
          const fl = this.peek().line;
          const f = this.ident('a field name');
          if (fields.some((g) => g.f === f)) throw new SepError(`field ${f} appears twice`, fl);
          this.expect(':');
          fields.push({ f, e: this.eat('_') ? null : this.expr() });
        } while (this.eat(','));
      }
      this.expect('}');
      return fields;
    }
    return [{ f: '', e: this.eat('_') ? null : this.expr() }];
  }

  // Pure formulas: ||, &&, !, comparisons.
  formula(): Formula {
    let f = this.conj();
    while (this.eat('||')) f = { k: 'or', f, g: this.conj() };
    return f;
  }
  private conj(): Formula {
    let f = this.neg();
    while (this.eat('&&')) f = { k: 'and', f, g: this.neg() };
    return f;
  }
  private neg(): Formula {
    if (this.eat('!')) return { k: 'not', f: this.neg() };
    if (this.eat('true')) return { k: 'bool', b: true };
    if (this.eat('false')) return { k: 'bool', b: false };
    if (this.is('(')) {
      const save = this.i;
      try {
        this.next();
        const f = this.formula();
        this.expect(')');
        const n = this.peek();
        if (!(n.t === 'op' && (CMP.has(n.v) || ['+', '-'].includes(n.v)))) return f;
      } catch { /* an expression in parentheses */ }
      this.i = save;
    }
    const a = this.expr();
    const op = this.peek();
    if (op.v === '|->') throw new SepError('a points-to fact p |-> v can only be used in an assertion, not in a condition', op.line);
    if (op.t !== 'op' || !CMP.has(op.v)) throw new SepError(`expected a comparison (==, !=, <, <=, >, >=) after ${printExpr(a)}, found ${op.v}`, op.line);
    this.next();
    const b = this.expr();
    const n = this.peek();
    if (n.t === 'op' && CMP.has(n.v)) throw new SepError(`chained comparisons are not allowed: write a ${op.v} b && b ${n.v} c`, n.line);
    return { k: 'cmp', op: op.v as CmpOp, a, b };
  }

  expr(): Expr {
    let a = this.unary();
    for (;;) {
      if (this.eat('+')) a = { k: 'add', a, b: this.unary() };
      else if (this.eat('-')) a = { k: 'sub', a, b: this.unary() };
      else return a;
    }
  }
  private unary(): Expr {
    if (this.eat('-')) {
      const a = this.unary();
      return a.k === 'num' ? { k: 'num', n: -a.n } : { k: 'neg', a };
    }
    const t = this.peek();
    if (t.t === 'num') { this.i++; return { k: 'num', n: Number(t.v) }; }
    if (this.eat('null')) return NULL;
    if (this.eat('(')) { const e = this.expr(); this.expect(')'); return e; }
    if (this.isIdent()) {
      this.i++;
      if (this.is('(')) throw new SepError(`a call ${t.v}(…) must be a statement of its own: write x := ${t.v}(…);`, t.line);
      if (this.is('.')) throw new SepError(`${t.v}.${this.peek(1).v} reads the heap: it must be a statement of its own, x := ${t.v}.${this.peek(1).v};`, t.line);
      return v(t.v);
    }
    if (t.v === '*') throw new SepError('*p reads the heap: it must be a statement of its own, x := *p;', t.line);
    throw new SepError(`expected a number or a variable, found ${t.v}`, t.line);
  }
}

function joinAll(as: Assertion[], line: number): Assertion {
  return { pure: as.flatMap((a) => a.pure), heap: as.flatMap((a) => a.heap), line: as[0]?.line ?? line };
}

export function parseSep(src: string): SProgram {
  return new Parser(lex(src)).program();
}

export function parseAssertion(src: string): Assertion {
  const p = new Parser(lex(src));
  return p.assertion(1);
}

export function tryParseSep(src: string): { ok: true; program: SProgram } | { ok: false; error: SepError } {
  try { return { ok: true, program: parseSep(src) }; } catch (e) {
    if (e instanceof SepError) return { ok: false, error: e };
    throw e;
  }
}

// ---------- Variables ----------

function exprVars(e: Expr, out: Set<string>) {
  switch (e.k) {
    case 'num': case 'old': return;
    case 'var': if (e.x !== 'null') out.add(e.x); return;
    case 'neg': exprVars(e.a, out); return;
    default: exprVars(e.a, out); exprVars(e.b, out);
  }
}
function formulaVars(f: Formula, out: Set<string>) {
  switch (f.k) {
    case 'bool': return;
    case 'cmp': exprVars(f.a, out); exprVars(f.b, out); return;
    case 'not': case 'tag': formulaVars(f.f, out); return;
    default: formulaVars(f.f, out); formulaVars(f.g, out);
  }
}
function atomVars(a: Atom, out: Set<string>) {
  if (a.k === 'pt') { exprVars(a.addr, out); for (const f of a.fields) if (f.e) exprVars(f.e, out); }
  else { exprVars(a.from, out); exprVars(a.to, out); }
}
function assertionVars(a: { pure: Formula[]; heap: Atom[] }): Set<string> {
  const out = new Set<string>();
  a.pure.forEach((f) => formulaVars(f, out));
  a.heap.forEach((x) => atomVars(x, out));
  return out;
}

/** The variables a list of statements assigns. */
export function assigned(ss: Stmt[], out = new Set<string>()): Set<string> {
  for (const s of ss) {
    switch (s.k) {
      case 'assign': case 'load': case 'alloc': out.add(s.x); break;
      case 'call': if (s.x) out.add(s.x); break;
      case 'if': assigned(s.then, out); assigned(s.else, out); break;
      case 'while': assigned(s.body, out); break;
    }
  }
  return out;
}

/** The program variables of a procedure: its parameters, its result, and the variables it assigns. */
export function programVars(p: SProc): Set<string> {
  return new Set([...p.params, ...(p.ret ? [p.ret] : []), ...assigned(p.body)]);
}

/** The logical variables of a procedure: the names of its precondition that are not program variables. */
export function logicalVars(p: SProc): Set<string> {
  const prog = programVars(p);
  return new Set([...assertionVars(p.requires)].filter((x) => !prog.has(x)));
}

function checkProc(p: SProc, procs: Map<string, SProc>) {
  if (p.ret && assertionVars(p.requires).has(p.ret)) throw new SepError(`the precondition can't mention the result ${p.ret}: it has no value yet`, p.requires.line);
  const walk = (ss: Stmt[]) => {
    for (const s of ss) {
      const target = s.k === 'assign' || s.k === 'load' || s.k === 'alloc' ? s.x : s.k === 'call' ? s.x : undefined;
      if (target && p.params.includes(target)) throw new SepError(`${target} is a parameter, and parameters can't be assigned: copy it into a local variable first`, s.line);
      if (s.k === 'call') {
        const q = procs.get(s.f);
        if (!q) throw new SepError(`there is no procedure named ${s.f}`, s.line);
        if (q.params.length !== s.args.length) throw new SepError(`${s.f} takes ${q.params.length} argument${q.params.length === 1 ? '' : 's'}, not ${s.args.length}`, s.line);
        if (s.x && !q.ret) throw new SepError(`${s.f} returns nothing: call it as a statement, ${s.f}(…);`, s.line);
      }
      if (s.k === 'if') { walk(s.then); walk(s.else); }
      if (s.k === 'while') walk(s.body);
    }
  };
  walk(p.body);
}

// ---------- Printing ----------

const EPREC: Record<Expr['k'], number> = { num: 9, var: 9, old: 9, add: 6, sub: 6, mul: 7, neg: 8 };

export function printExpr(e: Expr, p = 0): string {
  let s: string;
  switch (e.k) {
    case 'num': return e.n < 0 && p > 6 ? `(${e.n})` : String(e.n);
    case 'var': return e.x;
    case 'old': return `old(${e.x})`;
    case 'add': s = `${printExpr(e.a, 6)} + ${printExpr(e.b, 7)}`; break;
    case 'sub': s = `${printExpr(e.a, 6)} - ${printExpr(e.b, 7)}`; break;
    case 'mul': s = `${printExpr(e.a, 7)}*${printExpr(e.b, 8)}`; break;
    case 'neg': s = `-${printExpr(e.a, 8)}`; break;
  }
  return EPREC[e.k] < p ? `(${s})` : s;
}

const strip = (f: Formula): Formula => (f.k === 'tag' ? strip(f.f) : f);
const FPREC = { imp: 1, or: 2, and: 3, not: 4, cmp: 5, bool: 5 } as const;

export function printFormula(f: Formula, p = 0): string {
  f = strip(f);
  let s: string;
  switch (f.k) {
    case 'bool': return String(f.b);
    case 'cmp': s = `${printExpr(f.a)} ${f.op} ${printExpr(f.b)}`; break;
    case 'not': s = `!${printFormula(f.f, 6)}`; break;
    case 'and': s = `${printFormula(f.f, 3)} && ${printFormula(f.g, 4)}`; break;
    case 'or': s = `${printFormula(f.f, 2)} || ${printFormula(f.g, 3)}`; break;
    case 'imp': s = `${printFormula(f.f, 2)} ==> ${printFormula(f.g, 1)}`; break;
    case 'tag': throw new Error('unreachable');
  }
  return FPREC[f.k] < p ? `(${s})` : s;
}

export function printAtom(a: Atom): string {
  if (a.k === 'lseg') return isNull(a.to) ? `list(${printExpr(a.from)})` : `lseg(${printExpr(a.from)}, ${printExpr(a.to)})`;
  const val = (fl: Field) => (fl.e ? printExpr(fl.e) : '_');
  if (a.fields.length === 1 && a.fields[0].f === '') return `${printExpr(a.addr)} ↦ ${val(a.fields[0])}`;
  return `${printExpr(a.addr)} ↦ {${a.fields.map((fl) => `${fl.f}: ${val(fl)}`).join(', ')}}`;
}

/** An assertion or a symbolic heap, as the Lab prints it: the spatial atoms, then the pure facts, joined by *. */
export function printAssertion(a: { pure: Formula[]; heap: Atom[] }): string {
  const parts = [...a.heap.map(printAtom), ...a.pure.map((f) => { const s = printFormula(f); return strip(f).k === 'or' ? `(${s})` : s; })];
  return parts.length ? parts.join(' * ') : 'emp';
}

// ---------- Expressions: substitution and normal forms ----------

function isNull(e: Expr) { return e.k === 'var' && e.x === 'null'; }

export function substExpr(e: Expr, s: Map<string, Expr>): Expr {
  switch (e.k) {
    case 'num': case 'old': return e;
    case 'var': return s.get(e.x) ?? e;
    case 'neg': return { k: 'neg', a: substExpr(e.a, s) };
    default: return { k: e.k, a: substExpr(e.a, s), b: substExpr(e.b, s) };
  }
}
export function substFormula(f: Formula, s: Map<string, Expr>): Formula {
  switch (f.k) {
    case 'bool': return f;
    case 'cmp': return { k: 'cmp', op: f.op, a: substExpr(f.a, s), b: substExpr(f.b, s) };
    case 'not': return { k: 'not', f: substFormula(f.f, s) };
    case 'tag': return { k: 'tag', origin: f.origin, f: substFormula(f.f, s) };
    default: return { k: f.k, f: substFormula(f.f, s), g: substFormula(f.g, s) };
  }
}
function substAtom(a: Atom, s: Map<string, Expr>): Atom {
  if (a.k === 'lseg') return { k: 'lseg', from: norm(substExpr(a.from, s)), to: norm(substExpr(a.to, s)) };
  return { k: 'pt', addr: norm(substExpr(a.addr, s)), fields: a.fields.map((fl) => ({ f: fl.f, e: fl.e ? norm(substExpr(fl.e, s)) : null })) };
}

/** A linear expression as coefficients of its variables and a constant, or null if it isn't linear. */
function linear(e: Expr): { lin: Map<string, number>; k: number } | null {
  const lin = new Map<string, number>();
  let k = 0, ok = true;
  const go = (e: Expr, c: number) => {
    switch (e.k) {
      case 'num': k += c * e.n; return;
      case 'var': lin.set(e.x, (lin.get(e.x) ?? 0) + c); return;
      case 'neg': go(e.a, -c); return;
      case 'add': go(e.a, c); go(e.b, c); return;
      case 'sub': go(e.a, c); go(e.b, -c); return;
      case 'mul':
        if (e.a.k === 'num') { go(e.b, c * e.a.n); return; }
        if (e.b.k === 'num') { go(e.a, c * e.b.n); return; }
        ok = false; return;
      default: ok = false;
    }
  };
  go(e, 1);
  if (!ok) return null;
  for (const [x, c] of [...lin]) if (c === 0) lin.delete(x);
  return { lin, k };
}

function fromLinear(lin: Map<string, number>, k: number): Expr {
  let out: Expr | null = null;
  const order = [...lin].filter(([, c]) => c !== 0);
  // Keep the order in which the variables appear, but a positive one first.
  const firstPos = order.findIndex(([, c]) => c > 0);
  if (firstPos > 0) order.unshift(...order.splice(firstPos, 1));
  for (const [x, c] of order) {
    const term: Expr = Math.abs(c) === 1 ? v(x) : { k: 'mul', a: { k: 'num', n: Math.abs(c) }, b: v(x) };
    if (!out) out = c > 0 ? term : { k: 'neg', a: term };
    else out = { k: c > 0 ? 'add' : 'sub', a: out, b: term };
  }
  if (!out) return { k: 'num', n: k };
  if (k > 0) return { k: 'add', a: out, b: { k: 'num', n: k } };
  if (k < 0) return { k: 'sub', a: out, b: { k: 'num', n: -k } };
  return out;
}

/** A linear expression in normal form: variables in order with their coefficients, then the constant. */
function norm(e: Expr): Expr {
  const l = linear(e);
  return l ? fromLinear(l.lin, l.k) : e;
}
const key = (e: Expr) => printExpr(norm(e));

const NEG_OP: Record<CmpOp, CmpOp> = { '==': '!=', '!=': '==', '<': '>=', '<=': '>', '>': '<=', '>=': '<' };

/** A formula as a list of facts: conjunctions split, negations of comparisons pushed in, expressions normalized. */
function facts(f: Formula, neg = false): Formula[] {
  f = strip(f);
  switch (f.k) {
    case 'bool': return f.b !== neg ? [] : [{ k: 'bool', b: false }];
    case 'not': return facts(f.f, !neg);
    case 'and': if (!neg) return [...facts(f.f), ...facts(f.g)]; break;
    case 'or': if (neg) return [...facts(f.f, true), ...facts(f.g, true)]; break;
    case 'cmp': {
      const op = neg ? NEG_OP[f.op] : f.op;
      let a = norm(f.a), b = norm(f.b);
      // x + 1 >= 3 becomes x >= 2.
      const la = linear(a);
      if (b.k === 'num' && la && la.k !== 0 && la.lin.size) { b = { k: 'num', n: b.n - la.k }; a = fromLinear(la.lin, 0); }
      // x == null rather than null == x.
      if ((op === '==' || op === '!=') && (isNull(a) || (a.k === 'num' && b.k !== 'num'))) [a, b] = [b, a];
      return [{ k: 'cmp', op, a, b }];
    }
  }
  return [neg ? { k: 'not', f } : f];
}

// ---------- Symbolic heaps, and what they imply ----------

/** A symbolic heap: what the verifier knows at one point of one path. */
export interface SState { pure: Formula[]; heap: Atom[] }

const SUB = '₀₁₂₃₄₅₆₇₈₉';
const isFresh = (x: string) => [...x].some((c) => SUB.includes(c));

class Names {
  private n = new Map<string, number>();
  fresh(base: string): string {
    base = [...base].filter((c) => !SUB.includes(c)).join('');
    const k = (this.n.get(base) ?? 0) + 1;
    this.n.set(base, k);
    return base + String(k).split('').map((d) => SUB[Number(d)]).join('');
  }
}

/** What the pure facts and the shape of the heap imply: equalities (union–find) and disequalities. */
class Knowledge {
  private parent = new Map<string, string>();
  private diseq: [string, string][] = [];
  readonly contradiction: boolean;
  constructor(readonly st: SState) {
    for (const f of st.pure) {
      if (f.k === 'cmp' && f.op === '==') this.union(key(f.a), key(f.b));
    }
    for (const f of st.pure) if (f.k === 'cmp' && f.op === '!=') this.diseq.push([key(f.a), key(f.b)]);
    const pts = st.heap.filter((a): a is Extract<Atom, { k: 'pt' }> => a.k === 'pt');
    for (const a of pts) this.diseq.push([key(a.addr), 'null']);
    for (let i = 0; i < pts.length; i++) for (let j = i + 1; j < pts.length; j++) this.diseq.push([key(pts[i].addr), key(pts[j].addr)]);
    let bad = st.pure.some((f) => f.k === 'bool' && !f.b);
    if (!bad) bad = this.diseq.some(([a, b]) => this.find(a) === this.find(b));
    if (!bad) {
      // Two different numbers in one class.
      const nums = new Map<string, string>();
      for (const x of this.parent.keys()) {
        if (!/^-?[0-9]+$/.test(x)) continue;
        const r = this.find(x);
        if (nums.has(r) && nums.get(r) !== x) bad = true;
        nums.set(r, x);
      }
    }
    if (!bad && st.pure.some((f) => !(f.k === 'cmp' && (f.op === '==' || f.op === '!=')))) {
      bad = decide(st.pure, { k: 'bool', b: false }).status === 'proved';
    }
    this.contradiction = bad;
  }
  private find(x: string): string {
    let r = x;
    while (this.parent.has(r) && this.parent.get(r) !== r) r = this.parent.get(r)!;
    return r;
  }
  private union(a: string, b: string) {
    if (!this.parent.has(a)) this.parent.set(a, a);
    if (!this.parent.has(b)) this.parent.set(b, b);
    const ra = this.find(a), rb = this.find(b);
    if (ra !== rb) this.parent.set(ra, rb);
  }
  eq(a: Expr, b: Expr): boolean {
    const ka = key(a), kb = key(b);
    if (ka === kb || this.find(ka) === this.find(kb)) return true;
    if (/^-?[0-9]+$/.test(ka) && /^-?[0-9]+$/.test(kb)) return false;
    if (isSimple(a) && isSimple(b)) return false;
    return this.prove({ k: 'cmp', op: '==', a, b });
  }
  neq(a: Expr, b: Expr): boolean {
    const ra = this.find(key(a)), rb = this.find(key(b));
    if (ra === rb) return false;
    if (this.diseq.some(([x, y]) => (this.find(x) === ra && this.find(y) === rb) || (this.find(x) === rb && this.find(y) === ra))) return true;
    // Two different numbers.
    const num = (r: string) => [...this.parent.keys(), key(a), key(b)].find((x) => /^-?[0-9]+$/.test(x) && this.find(x) === r);
    const na = num(ra), nb = num(rb);
    if (na !== undefined && nb !== undefined && na !== nb) return true;
    // An address that is allocated, and one that is null or allocated elsewhere.
    if (this.allocated(a) && this.nullOrElsewhere(b, a)) return true;
    if (this.allocated(b) && this.nullOrElsewhere(a, b)) return true;
    if (isSimple(a) && isSimple(b)) return false;
    return this.prove({ k: 'cmp', op: '!=', a, b });
  }
  /** Is there a cell at e? */
  allocated(e: Expr): boolean { return this.st.heap.some((a) => a.k === 'pt' && this.eqSimple(a.addr, e)); }
  /** Is e null, or the address of a cell or the start of a list other than the cell at `other`? Then e can't be inside that cell, or a segment that doesn't contain it. */
  nullOrElsewhere(e: Expr, other?: Expr, except?: Atom): boolean {
    if (this.eqSimple(e, NULL)) return true;
    return this.st.heap.some((a) => a !== except && (a.k === 'pt'
      ? this.eqSimple(a.addr, e) && !(other && this.eqSimple(a.addr, other))
      : this.eqSimple(a.from, e) && isNull(a.to)));
  }
  eqSimple(a: Expr, b: Expr) { const ka = key(a), kb = key(b); return ka === kb || this.find(ka) === this.find(kb); }
  prove(f: Formula): boolean {
    const g = strip(f);
    if (g.k === 'bool') return g.b || this.contradiction;
    if (g.k === 'cmp' && g.op === '==' && this.eqSimple(g.a, g.b)) return true;
    if (g.k === 'cmp' && g.op === '!=' && this.neqQuick(g.a, g.b)) return true;
    const hyps: Formula[] = [...this.st.pure];
    for (const a of this.st.heap) if (a.k === 'pt') hyps.push({ k: 'cmp', op: '!=', a: a.addr, b: NULL });
    return decide(hyps, f).status === 'proved';
  }
  private neqQuick(a: Expr, b: Expr) {
    const ra = this.find(key(a)), rb = this.find(key(b));
    return this.diseq.some(([x, y]) => (this.find(x) === ra && this.find(y) === rb) || (this.find(x) === rb && this.find(y) === ra))
      || (this.allocated(a) && this.nullOrElsewhere(b, a)) || (this.allocated(b) && this.nullOrElsewhere(a, b));
  }
  /** The program variables equal to e. */
  namesOf(e: Expr, vars: string[]): string[] { return vars.filter((x) => this.eqSimple(v(x), e)); }
}

const isSimple = (e: Expr) => e.k === 'var' || e.k === 'num';

// ---------- Normalizing symbolic heaps ----------

function stateKey(s: SState) { return printAssertion(s); }

/**
 * Tidy a symbolic heap: split and normalize the pure facts, replace each fresh name that is equal to
 * something else by that thing, forget facts about fresh names that appear nowhere else, and drop
 * list segments that must be empty.
 */
function tidy(s: SState): SState {
  let pure: Formula[] = s.pure.flatMap((f) => facts(f));
  let heap = s.heap.map((a) => substAtom(a, new Map()));
  const apply = (m: Map<string, Expr>) => {
    pure = pure.flatMap((f) => facts(substFormula(f, m)));
    heap = heap.map((a) => substAtom(a, m));
  };
  for (let round = 0; round < 100; round++) {
    // 1. A fresh name equal to an expression without it: replace it.
    let done = true;
    for (const [i, f] of pure.entries()) {
      if (f.k !== 'cmp' || f.op !== '==') continue;
      const tryElim = (x: Expr, t: Expr) => {
        if (x.k !== 'var' || !isFresh(x.x)) return false;
        const vs = new Set<string>(); exprVars(t, vs);
        if (vs.has(x.x)) return false;
        // Rather keep a fresh name than replace it by another fresh one, unless both are fresh.
        if (t.k === 'var' && isFresh(t.x) && x.x < t.x) return false;
        pure.splice(i, 1);
        apply(new Map([[x.x, t]]));
        return true;
      };
      if (tryElim(f.a, f.b) || tryElim(f.b, f.a)) { done = false; break; }
      // x == x₁ + 1: solve for the fresh name, x₁ == x - 1.
      const l = linear({ k: 'sub', a: f.a, b: f.b });
      const fx = l && [...l.lin].find(([x, c]) => isFresh(x) && Math.abs(c) === 1);
      if (l && fx) {
        const [x, c] = fx;
        const rest = new Map([...l.lin].filter(([y]) => y !== x).map(([y, d]) => [y, -d * c]));
        pure.splice(i, 1);
        apply(new Map([[x, fromLinear(rest, -l.k * c)]]));
        done = false;
        break;
      }
    }
    if (!done) continue;
    // 2. Segments that must be empty.
    const k = new Knowledge({ pure, heap });
    if (k.contradiction) break;
    const idx = heap.findIndex((a) => a.k === 'lseg' && (k.eqSimple(a.from, a.to)
      || k.eqSimple(a.from, NULL)
      || heap.some((b) => b !== a && b.k === 'pt' && k.eqSimple(b.addr, a.from))));
    if (idx >= 0) {
      const a = heap[idx] as Extract<Atom, { k: 'lseg' }>;
      heap.splice(idx, 1);
      if (!k.eqSimple(a.from, a.to)) pure.push(...facts({ k: 'cmp', op: '==', a: a.from, b: a.to }));
      continue;
    }
    break;
  }
  // 3. Forget pure facts that only talk about fresh names used nowhere else; drop duplicates and x == x.
  const seen = new Set<string>();
  const out: Formula[] = [];
  const heapVars = new Set<string>(); heap.forEach((a) => atomVars(a, heapVars));
  for (const [i, f] of pure.entries()) {
    const s = printFormula(f);
    if (seen.has(s)) continue;
    if (f.k === 'cmp' && f.op === '==' && key(f.a) === key(f.b)) continue;
    // p != null is implied by a cell at p.
    if (f.k === 'cmp' && f.op === '!=' && isNull(f.b) && heap.some((a) => a.k === 'pt' && key(a.addr) === key(f.a))) continue;
    const vs = new Set<string>(); formulaVars(f, vs);
    const lonely = [...vs].some((x) => isFresh(x) && !heapVars.has(x) && !pure.some((g, j) => j !== i && (() => { const ws = new Set<string>(); formulaVars(g, ws); return ws.has(x); })()));
    if (lonely && !(f.k === 'bool')) continue;
    seen.add(s);
    out.push(f);
  }
  return { pure: out, heap };
}

/** Replace a program variable by a fresh name, everywhere: what it meant before an assignment. */
function rename(s: SState, x: string, names: Names): { s: SState; old: string } | { s: SState; old: null } {
  const vs = assertionVars(s);
  if (!vs.has(x)) return { s, old: null };
  const old = names.fresh(x);
  const m = new Map([[x, v(old)]]);
  return { s: { pure: s.pure.map((f) => substFormula(f, m)), heap: s.heap.map((a) => substAtom(a, m)) }, old };
}

// ---------- Entailment, with frame inference ----------

/** The result of checking that a symbolic heap implies an assertion, A ⊢ B * F. */
export interface Entailment {
  ok: boolean;
  /** What was left over, the frame F (when ok). */
  frame: Atom[];
  /** The values found for the existential variables of B. */
  inst: Map<string, Expr>;
  /** The symbolic heap A, after unfolding lists. */
  base: SState;
  /** What the prover did, one line each. */
  steps: string[];
  reason?: string;
  /** A ⊢ B holds because A is impossible. */
  vacuous?: boolean;
}

function cellFields(a: Extract<Atom, { k: 'pt' }>) { return a.fields.map((f) => f.f); }
const isListCell = (a: Extract<Atom, { k: 'pt' }>) => a.fields.length === 2 && LIST_FIELDS.every((f) => a.fields.some((g) => g.f === f));
const fieldOf = (a: Extract<Atom, { k: 'pt' }>, f: string) => a.fields.find((g) => g.f === f)?.e ?? null;

/** Unfold the list segment at index i: lseg(x, y) with x != y is a cell at x followed by a segment. */
function unfold(s: SState, i: number, names: Names): SState {
  const a = s.heap[i] as Extract<Atom, { k: 'lseg' }>;
  const val = v(names.fresh('v')), nxt = v(names.fresh('n'));
  const heap = [...s.heap];
  heap.splice(i, 1, { k: 'pt', addr: a.from, fields: [{ f: 'val', e: val }, { f: 'next', e: nxt }] }, { k: 'lseg', from: nxt, to: a.to });
  return { pure: s.pure, heap };
}

/**
 * Does the symbolic heap s imply goal * F, for some frame F? The names in ex are existential: the
 * prover looks for their values. Each atom of the goal is matched with an atom of s at the same
 * address, unfolding a list segment into its first cell when needed, or folding cells into a list
 * segment; whatever is not matched is the frame.
 */
export function entails(s0: SState, goal: { pure: Formula[]; heap: Atom[] }, ex: Set<string>, names: Names): Entailment {
  let s = tidy(s0);
  const steps: string[] = [];
  const inst = new Map<string, Expr>();
  const fail = (reason: string): Entailment => ({ ok: false, frame: [], inst, base: s, steps, reason });
  let k = new Knowledge(s);
  if (k.contradiction) return { ok: true, frame: [], inst, base: s, steps: ['the facts contradict each other: this case can\'t happen'], vacuous: true };
  // Wildcards _ in the goal become existentials of their own.
  const goals: Atom[] = goal.heap.map((a) => a.k === 'pt' ? { ...a, fields: a.fields.map((fl) => fl.e ? fl : { f: fl.f, e: v(names.fresh('_')) }) } : a);
  for (const a of goals) if (a.k === 'pt') for (const fl of a.fields) if (fl.e?.k === 'var' && fl.e.x.startsWith('_')) ex = new Set([...ex, fl.e.x]);
  const pending: { f: Formula; ctx?: string }[] = goal.pure.map((f) => ({ f }));
  const used = new Set<Atom>();
  /** Which goal atom used each atom of s, for messages. */
  const usedFor = new Map<Atom, string>();
  const unbound = (e: Expr) => { const vs = new Set<string>(); exprVars(e, vs); return [...vs].filter((x) => ex.has(x) && !inst.has(x)); };
  const sub = (e: Expr) => norm(substExpr(e, inst));
  const avail = () => s.heap.filter((a) => !used.has(a));
  const takenMsg = (e: Expr) => {
    const t = [...used].find((a) => (a.k === 'pt' ? k.eqSimple(a.addr, e) : k.eqSimple(a.from, e)));
    return t ? `the ${t.k === 'pt' ? 'cell' : 'list'} at ${printExpr(e)} is already used for ${usedFor.get(t)}, and * needs separate parts of the heap` : '';
  };

  // Goal atoms: list segments first (their side conditions may need cells that a goal cell would use), then cells.
  const queue = [...goals.filter((a) => a.k === 'lseg'), ...goals.filter((a) => a.k === 'pt')];
  let guard = 0;
  while (queue.length) {
    if (++guard > 400) return fail('the prover gave up');
    // Pick the first goal whose address is known.
    const gi = queue.findIndex((a) => !unbound(a.k === 'pt' ? a.addr : a.from).length);
    if (gi < 0) return fail(`can't tell where ${printAtom(substAtom(queue[0], inst))} is`);
    const g = queue.splice(gi, 1)[0];
    if (g.k === 'pt') {
      const addr = sub(g.addr);
      const shown = printAtom(substAtom(g, inst));
      const cell = avail().find((a) => a.k === 'pt' && k.eqSimple(a.addr, addr)) as Extract<Atom, { k: 'pt' }> | undefined;
      if (cell) {
        for (const fl of g.fields) {
          const have = fieldOf(cell, fl.f);
          if (!have) return fail(`the cell ${printAtom(cell)} has no field ${fl.f || '(it has fields ' + cellFields(cell).join(', ') + ')'}`);
          const want = sub(fl.e!);
          if (want.k === 'var' && ex.has(want.x) && !inst.has(want.x)) inst.set(want.x, have);
          else pending.push({ f: { k: 'cmp', op: '==', a: have, b: want }, ctx: `${shown}: the cell at ${printExpr(addr)} holds ${printExpr(have)}${fl.f ? ` in field ${fl.f}` : ''}, and` });
        }
        used.add(cell); usedFor.set(cell, shown);
        steps.push(`${shown}: matched with ${printAtom(cell)}`);
        continue;
      }
      const li = s.heap.findIndex((a) => !used.has(a) && a.k === 'lseg' && k.eqSimple(a.from, addr));
      if (li >= 0) {
        const l = s.heap[li] as Extract<Atom, { k: 'lseg' }>;
        if (!k.neq(l.from, l.to)) return fail(`${shown} needs a cell at ${printExpr(addr)}, and ${printAtom(l)} might be empty`);
        steps.push(`unfold ${printAtom(l)}: it isn't empty, so it starts with a cell`);
        s = unfold(s, li, names);
        k = new Knowledge(s);
        queue.unshift(g);
        continue;
      }
      return fail(`${shown}: ${takenMsg(addr) || `there is no cell at ${printExpr(addr)} in the heap`}`);
    }
    // A list segment.
    const from = sub(g.from);
    if (unbound(g.to).length === 1 && g.to.k === 'var') {
      // lseg(x, ?y): take the end of a segment that starts at x.
      const l = avail().find((a) => a.k === 'lseg' && k.eqSimple(a.from, from)) as Extract<Atom, { k: 'lseg' }> | undefined;
      if (l) inst.set(g.to.x, l.to);
      else return fail(`can't tell where ${printAtom(substAtom(g, inst))} ends`);
    }
    const to = sub(g.to);
    const shown = printAtom({ k: 'lseg', from, to });
    if (k.eqSimple(from, to)) { steps.push(`${shown}: empty, since ${printExpr(from)} == ${printExpr(to)}`); continue; }
    const seg = avail().find((a) => a.k === 'lseg' && k.eqSimple(a.from, from)) as Extract<Atom, { k: 'lseg' }> | undefined;
    if (seg && k.eqSimple(seg.to, to)) { used.add(seg); usedFor.set(seg, shown); steps.push(`${shown}: matched with ${printAtom(seg)}`); continue; }
    if (seg) {
      // lseg(x, z) * lseg(z, y) ⊢ lseg(x, y), when y is null or allocated elsewhere (so it isn't inside the first part).
      if (!k.nullOrElsewhere(to, undefined, seg)) return fail(`${shown}: ${printAtom(seg)} could go through ${printExpr(to)}, since nothing says that ${printExpr(to)} is null or another cell`);
      used.add(seg); usedFor.set(seg, shown);
      steps.push(`${shown}: starts with ${printAtom(seg)}, then needs ${printAtom({ k: 'lseg', from: seg.to, to })}`);
      queue.unshift({ k: 'lseg', from: seg.to, to });
      continue;
    }
    const cell = avail().find((a) => a.k === 'pt' && k.eqSimple(a.addr, from)) as Extract<Atom, { k: 'pt' }> | undefined;
    if (cell) {
      if (!isListCell(cell)) return fail(`${shown}: the cell ${printAtom(cell)} is not a list cell, which has fields val and next`);
      if (!k.neq(from, to)) return fail(`${shown}: can't fold the cell ${printAtom(cell)} into it, since ${printExpr(from)} might be ${printExpr(to)}`);
      used.add(cell); usedFor.set(cell, shown);
      const nxt = fieldOf(cell, 'next')!;
      steps.push(`${shown}: fold the cell ${printAtom(cell)}, then needs ${printAtom({ k: 'lseg', from: nxt, to })}`);
      queue.unshift({ k: 'lseg', from: nxt, to });
      continue;
    }
    if (takenMsg(from)) return fail(`${shown}: ${takenMsg(from)}`);
    if (!k.neq(from, to)) return fail(`${shown}: nothing in the heap starts at ${printExpr(from)}, so it must be empty, but ${printExpr(from)} == ${printExpr(to)} can't be proved`);
    return fail(`${shown}: there is no cell at ${printExpr(from)} in the heap`);
  }
  // Pure facts: first, equalities that give values to existentials.
  for (let changed = true; changed;) {
    changed = false;
    for (const { f } of pending) {
      const g = strip(substFormula(f, inst));
      if (g.k !== 'cmp' || g.op !== '==') continue;
      for (const [x, t] of [[g.a, g.b], [g.b, g.a]] as const) {
        if (x.k === 'var' && ex.has(x.x) && !inst.has(x.x) && !unbound(t).length) { inst.set(x.x, norm(t)); changed = true; break; }
      }
    }
  }
  for (const { f, ctx } of pending) {
    const g = substFormula(f, inst);
    const vs = new Set<string>(); formulaVars(g, vs);
    const free = [...vs].filter((x) => ex.has(x) && !inst.has(x));
    if (free.length) return fail(`can't find a value for ${free.join(', ')}`);
    if (strip(g).k === 'bool' && (strip(g) as { b: boolean }).b) continue;
    if (!k.prove(g)) return fail(`${ctx ? `${ctx} ` : ''}${printFormula(norm1(g))} can't be proved`);
    if (!(g.k === 'cmp' && g.op === '==' && key(g.a) === key(g.b))) steps.push(`${printFormula(norm1(g))}: proved`);
  }
  const frame = avail();
  return { ok: true, frame, inst, base: s, steps };
}

function norm1(f: Formula): Formula {
  const fs = facts(f);
  return fs.length === 1 ? fs[0] : f;
}

// ---------- Symbolic execution ----------

export type ProblemKind = 'fault' | 'leak' | 'post' | 'inv-entry' | 'inv-body' | 'call' | 'assert';

export interface Problem { line: number; kind: ProblemKind; message: string; state: string; steps?: string[] }

/** One row of the trace: a statement, and the symbolic heaps after it (one per path). */
export interface TraceRow {
  line: number; text: string; depth: number;
  states: SState[];
  /** Atoms of each state that were not touched: the frame of a call or a loop. */
  frames?: Atom[][];
  note?: string;
  bad?: boolean;
}

export interface SepResult {
  proc: SProc;
  ok: boolean;
  problems: Problem[];
  trace: TraceRow[];
  /** The program variables, for drawing heaps. */
  vars: string[];
}

const KIND_LABEL: Record<ProblemKind, string> = {
  fault: 'memory fault', leak: 'memory leak', post: 'postcondition', 'inv-entry': 'invariant on entry',
  'inv-body': 'invariant preserved by the body', call: 'precondition of the call', assert: 'assertion',
};
export const problemLabel = (p: Problem) => KIND_LABEL[p.kind];

const stmtText = (s: Stmt): string => {
  switch (s.k) {
    case 'assign': return `${s.x} := ${printExpr(s.e)};`;
    case 'load': return s.f ? `${s.x} := ${s.p}.${s.f};` : `${s.x} := *${s.p};`;
    case 'store': return s.f ? `${s.p}.${s.f} := ${printExpr(s.e)};` : `*${s.p} := ${printExpr(s.e)};`;
    case 'alloc': return s.fields.length === 1 && s.fields[0].f === '' ? `${s.x} := new(${printExpr(s.fields[0].e)});` : `${s.x} := new {${s.fields.map((f) => `${f.f}: ${printExpr(f.e)}`).join(', ')}};`;
    case 'free': return `free ${s.p};`;
    case 'skip': return 'skip;';
    case 'assert': return `assert ${printAssertion(s.a)};`;
    case 'call': return `${s.x ? `${s.x} := ` : ''}${s.f}(${s.args.map((a) => printExpr(a)).join(', ')});`;
    case 'if': return `if ${printFormula(s.c)}`;
    case 'while': return `while ${printFormula(s.c)}`;
  }
};

class Exec {
  readonly names = new Names();
  readonly problems: Problem[] = [];
  readonly trace: TraceRow[] = [];
  constructor(readonly proc: SProc, readonly procs: Map<string, SProc>, readonly prog: Set<string>, readonly logical: Set<string>) {}

  private problem(line: number, kind: ProblemKind, message: string, s: SState, steps?: string[]) {
    const state = printAssertion(s);
    if (this.problems.some((p) => p.line === line && p.kind === kind && p.message === message)) return;
    this.problems.push({ line, kind, message, state, ...(steps ? { steps } : {}) });
  }

  /** The existential variables of an assertion: names that are neither program nor logical variables. */
  existentials(a: { pure: Formula[]; heap: Atom[] }, prog = this.prog, logical = this.logical): Set<string> {
    return new Set([...assertionVars(a)].filter((x) => !prog.has(x) && !logical.has(x)));
  }

  /** An assertion as a symbolic heap to start from: its existentials and wildcards get fresh names. */
  assume(a: { pure: Formula[]; heap: Atom[] }, ex: Set<string>): SState {
    const m = new Map<string, Expr>();
    for (const x of ex) m.set(x, v(this.names.fresh(x)));
    const heap = a.heap.map((at) => at.k === 'pt' ? { ...at, fields: at.fields.map((fl) => ({ f: fl.f, e: fl.e ?? v(this.names.fresh('v')) })) } : at);
    return { pure: a.pure.map((f) => substFormula(f, m)), heap: heap.map((at) => substAtom(at, m)) };
  }

  /** Find the cell at p (unfolding a list if needed), for reading, writing or freeing field f. */
  private locate(s: SState, p: string, f: string | null, line: number): { s: SState; i: number } | null {
    const k = new Knowledge(s);
    if (k.contradiction) return null;
    const pe = v(p);
    let i = s.heap.findIndex((a) => a.k === 'pt' && k.eqSimple(a.addr, pe));
    if (i < 0) {
      const li = s.heap.findIndex((a) => a.k === 'lseg' && k.eqSimple(a.from, pe));
      if (li >= 0) {
        const l = s.heap[li] as Extract<Atom, { k: 'lseg' }>;
        if (!k.neq(l.from, l.to)) {
          this.problem(line, 'fault', `${p} might be ${isNull(l.to) ? 'null' : printExpr(l.to)}: ${printAtom(l)} might be empty, so there may be no cell at ${p}`, s);
          return null;
        }
        s = unfold(s, li, this.names);
        i = li;
      }
    }
    if (i < 0) {
      const why = k.eqSimple(pe, NULL) ? `${p} is null` : 'the heap has no cell there (it was never allocated, or it was freed)';
      this.problem(line, 'fault', `${f === null ? `free ${p}` : f ? `${p}.${f}` : `*${p}`}: ${why}`, s);
      return null;
    }
    const cell = s.heap[i] as Extract<Atom, { k: 'pt' }>;
    if (f !== null && !fieldOf(cell, f)) {
      this.problem(line, 'fault', `the cell ${printAtom(cell)} has no field ${f || '* (use the name of a field)'}`, s);
      return null;
    }
    return { s, i };
  }

  private add(s: SState, ...fs: Formula[]): SState | null {
    const r = tidy({ pure: [...s.pure, ...fs.flatMap((f) => facts(f))], heap: s.heap });
    return new Knowledge(r).contradiction ? null : r;
  }

  private assign(s: SState, x: string, rhs: (old: (e: Expr) => Expr) => Expr | null, extra?: (old: (e: Expr) => Expr) => Atom[]): SState {
    const r = rename(s, x, this.names);
    const m = r.old ? new Map([[x, v(r.old)]]) : new Map<string, Expr>();
    const old = (e: Expr) => substExpr(e, m);
    const e = rhs(old);
    const heap = [...r.s.heap, ...(extra ? extra(old) : [])];
    return tidy({ pure: e ? [...r.s.pure, { k: 'cmp', op: '==', a: v(x), b: e }] : r.s.pure, heap });
  }

  private step(s: SState, st: Exclude<Stmt, { k: 'if' | 'while' }>): { out: SState[]; frame?: Atom[]; note?: string } {
    switch (st.k) {
      case 'skip': return { out: [s] };
      case 'assign': return { out: [this.assign(s, st.x, (old) => old(st.e))] };
      case 'load': {
        const r = this.locate(s, st.p, st.f, st.line);
        if (!r) return { out: [] };
        const val = fieldOf(r.s.heap[r.i] as Extract<Atom, { k: 'pt' }>, st.f)!;
        return { out: [this.assign(r.s, st.x, (old) => old(val))] };
      }
      case 'store': {
        const r = this.locate(s, st.p, st.f, st.line);
        if (!r) return { out: [] };
        const cell = r.s.heap[r.i] as Extract<Atom, { k: 'pt' }>;
        const heap = [...r.s.heap];
        heap[r.i] = { k: 'pt', addr: cell.addr, fields: cell.fields.map((fl) => fl.f === st.f ? { f: fl.f, e: st.e } : fl) };
        return { out: [tidy({ pure: r.s.pure, heap })] };
      }
      case 'alloc':
        return { out: [this.assign(s, st.x, () => null, (old) => [{ k: 'pt', addr: v(st.x), fields: st.fields.map((fl) => ({ f: fl.f, e: old(fl.e) })) }])] };
      case 'free': {
        const r = this.locate(s, st.p, null, st.line);
        if (!r) return { out: [] };
        const heap = [...r.s.heap];
        heap.splice(r.i, 1);
        return { out: [tidy({ pure: r.s.pure, heap })] };
      }
      case 'assert': {
        const e = entails(s, st.a, this.existentials(st.a), this.names);
        if (!e.ok) { this.problem(st.line, 'assert', e.reason!, e.base, e.steps); return { out: [] }; }
        return { out: [s] };
      }
      case 'call': {
        const q = this.procs.get(st.f)!;
        const qprog = programVars(q), qlog = logicalVars(q);
        // The callee's precondition, with its parameters replaced by the arguments; its logical
        // variables and existentials are found by matching.
        const pm = new Map<string, Expr>(q.params.map((x, i) => [x, st.args[i]]));
        // Rename the callee's other names apart from ours.
        const ren = new Map<string, Expr>();
        const theirs = new Set([...assertionVars(q.requires), ...assertionVars(q.ensures)].filter((x) => !q.params.includes(x) && x !== q.ret));
        for (const x of theirs) ren.set(x, v(this.names.fresh(x)));
        const all = new Map([...pm, ...ren]);
        const pre = { pure: q.requires.pure.map((f) => substFormula(f, all)), heap: q.requires.heap.map((a) => substAtom(a, all)) };
        const ex = new Set([...theirs].map((x) => (ren.get(x) as { x: string }).x));
        const e = entails(s, pre, ex, this.names);
        if (!e.ok) {
          this.problem(st.line, 'call', `${st.f}'s precondition ${printAssertion(q.requires)} doesn't hold: ${e.reason}`, e.base, e.steps);
          return { out: [] };
        }
        if (e.vacuous) return { out: [] };
        // The frame, with the result's old value renamed; then the postcondition.
        let frame: SState = { pure: e.base.pure, heap: e.frame };
        let post = { pure: q.ensures.pure.map((f) => substFormula(f, all)), heap: q.ensures.heap.map((a) => substAtom(a, all)) };
        const inst = new Map(e.inst);
        post = { pure: post.pure.map((f) => substFormula(f, inst)), heap: post.heap.map((a) => substAtom(a, inst)) };
        if (st.x) {
          const r = rename(frame, st.x, this.names);
          frame = r.s;
          if (r.old) {
            const m = new Map([[st.x, v(r.old)]]);
            post = { pure: post.pure.map((f) => substFormula(f, m)), heap: post.heap.map((a) => substAtom(a, m)) };
          }
          const rm = new Map([[q.ret!, v(st.x)]]);
          post = { pure: post.pure.map((f) => substFormula(f, rm)), heap: post.heap.map((a) => substAtom(a, rm)) };
        }
        // Names of the postcondition that the precondition didn't fix: fresh values.
        const left = new Set([...ex].filter((x) => !inst.has(x)));
        const fresh = this.assume(post, left);
        void qprog; void qlog;
        const out = this.add({ pure: [...frame.pure, ...fresh.pure], heap: [...fresh.heap, ...frame.heap] });
        return { out: out ? [out] : [], frame: e.frame, note: e.frame.length ? `frame: ${e.frame.map(printAtom).join(' * ')}` : 'frame: emp' };
      }
    }
  }

  private row(r: TraceRow) { this.trace.push(r); }

  exec(ss: Stmt[], states: SState[], depth: number): SState[] {
    for (const st of ss) {
      if (!states.length) break;
      const before = this.problems.length;
      if (st.k === 'if') {
        const th: SState[] = [], el: SState[] = [];
        for (const s of states) {
          const a = this.add(s, st.c); if (a) th.push(a);
          const b = this.add(s, { k: 'not', f: st.c }); if (b) el.push(b);
        }
        this.row({ line: st.line, text: stmtText(st), depth, states: th, note: th.length ? (el.length ? 'then: the condition is true' : 'then: the condition is always true') : 'the condition is never true here' });
        const o1 = this.exec(st.then, th, depth + 1);
        let o2 = el;
        if (st.else.length || el.length) {
          this.row({ line: st.elseLine ?? st.line, text: 'else', depth, states: el, note: el.length ? 'else: the condition is false' : 'the condition is never false here' });
          o2 = this.exec(st.else, el, depth + 1);
        }
        states = dedupe([...o1, ...o2]);
        this.row({ line: st.endLine, text: '}', depth, states, note: states.length > 1 ? `${states.length} cases, one per path` : undefined });
        continue;
      }
      if (st.k === 'while') {
        states = this.loop(st, states, depth);
        continue;
      }
      const out: SState[] = [];
      const frames: Atom[][] = [];
      let note: string | undefined;
      for (const s of states) {
        const r = this.step(s, st);
        for (const o of r.out) { out.push(o); frames.push(r.frame ?? []); }
        if (r.note) note = r.note;
      }
      states = out;
      const bad = this.problems.length > before;
      this.row({ line: st.line, text: stmtText(st), depth, states, ...(st.k === 'call' ? { frames } : {}), ...(note ? { note } : {}), ...(bad ? { bad, note: this.problems[this.problems.length - 1].message } : {}) });
    }
    return states;
  }

  private loop(st: Extract<Stmt, { k: 'while' }>, states: SState[], depth: number): SState[] {
    const ex = this.existentials(st.inv);
    const frames: Atom[][] = [];
    const entryOk: SState[] = [];
    const before = this.problems.length;
    for (const s of states) {
      const e = entails(s, st.inv, ex, this.names);
      if (!e.ok) { this.problem(st.inv.line, 'inv-entry', e.reason!, e.base, e.steps); continue; }
      if (e.vacuous) continue;
      frames.push(e.frame);
      entryOk.push({ pure: [], heap: e.frame });
    }
    const mod = assigned(st.body);
    this.row({ line: st.line, text: stmtText(st), depth, states: entryOk.length ? [this.assume(st.inv, ex)] : [], frames: entryOk.map(() => []),
      note: this.problems.length > before ? this.problems[this.problems.length - 1].message
        : `the invariant holds on entry${frames.some((f) => f.length) ? `; frame: ${frames.map((f) => f.map(printAtom).join(' * ') || 'emp').join(' | ')}` : ''}`,
      ...(this.problems.length > before ? { bad: true } : {}) });
    // The body, from the invariant and the condition.
    const start = this.add(this.assume(st.inv, ex), st.c);
    this.row({ line: st.line, text: 'loop body starts', depth: depth + 1, states: start ? [start] : [], note: 'from the invariant and the condition, and nothing else' });
    if (start) {
      const ends = this.exec(st.body, [start], depth + 1);
      const b2 = this.problems.length;
      for (const s of ends) {
        const e = entails(s, st.inv, ex, this.names);
        if (!e.ok) { this.problem(st.endLine, 'inv-body', e.reason!, e.base, e.steps); continue; }
        if (e.frame.length) this.problem(st.endLine, 'leak', `the body leaves ${e.frame.map(printAtom).join(' * ')}, which the invariant doesn't mention: it is lost at the next iteration`, e.base, e.steps);
      }
      this.row({ line: st.endLine, text: '} (back to the condition)', depth: depth + 1, states: ends,
        note: this.problems.length > b2 ? this.problems[this.problems.length - 1].message : 'the body preserves the invariant', ...(this.problems.length > b2 ? { bad: true } : {}) });
    }
    // After the loop: the invariant, the condition false, and each entry's frame (with the variables the loop changes renamed).
    const out: SState[] = [];
    for (const f of frames) {
      let fr: SState = { pure: [], heap: f };
      for (const x of mod) fr = rename(fr, x, this.names).s;
      const inv = this.assume(st.inv, ex);
      const s = this.add({ pure: inv.pure, heap: [...inv.heap, ...fr.heap] }, { k: 'not', f: st.c });
      if (s) out.push(s);
    }
    const res = dedupe(out);
    this.row({ line: st.endLine, text: 'after the loop', depth, states: res, frames: res.map((s) => s.heap.filter((a) => frames.some((f) => f.length && f.some((b) => printAtom(b) === printAtom(a))))), note: 'the invariant, and the condition is false' });
    return res;
  }
}

function dedupe(ss: SState[]): SState[] {
  const seen = new Set<string>();
  return ss.filter((s) => { const k = stateKey(s); if (seen.has(k)) return false; seen.add(k); return true; });
}

export function verifyProc(p: SProc, procs: Map<string, SProc>): SepResult {
  const prog = programVars(p), logical = logicalVars(p);
  const x = new Exec(p, procs, prog, logical);
  const pre = tidy(x.assume(p.requires, new Set()));
  x.trace.push({ line: p.line, text: `proc ${p.name}(${p.params.join(', ')})`, depth: 0, states: [pre], note: 'the precondition' });
  const pk = new Knowledge(pre);
  const ends = pk.contradiction ? [] : x.exec(p.body, [pre], 1);
  const ex = x.existentials(p.ensures);
  const before = x.problems.length;
  for (const s of ends) {
    const e = entails(s, p.ensures, ex, x.names);
    if (!e.ok) { x.problems.push({ line: p.ensures.line, kind: 'post', message: e.reason!, state: printAssertion(e.base), steps: e.steps }); continue; }
    if (e.frame.length) x.problems.push({ line: p.endLine, kind: 'leak', message: `${e.frame.map(printAtom).join(' * ')} ${e.frame.length > 1 ? 'are' : 'is'} still owned at the end, and the postcondition doesn't mention ${e.frame.length > 1 ? 'them' : 'it'}: nobody can free ${e.frame.length > 1 ? 'them' : 'it'} any more`, state: printAssertion(e.base), steps: e.steps });
  }
  const bad = x.problems.length > before;
  x.trace.push({ line: p.endLine, text: '}', depth: 0, states: ends, note: pk.contradiction ? 'the precondition is impossible: nothing to check' : bad ? x.problems[x.problems.length - 1].message : !ends.length ? 'no path gets here without a problem' : 'the postcondition holds, with nothing left over', ...(bad ? { bad } : {}) });
  x.problems.sort((a, b) => a.line - b.line);
  return { proc: p, ok: !x.problems.length, problems: x.problems, trace: x.trace, vars: [...prog, ...logical].filter((y) => y !== 'null') };
}

export function verifyProgram(prog: SProgram): SepResult[] {
  const procs = new Map(prog.procs.map((p) => [p.name, p]));
  return prog.procs.map((p) => verifyProc(p, procs));
}
export const verifySource = (src: string) => verifyProgram(parseSep(src));

/** One-line verdicts, for tests: ✓, or ✗ with the problems. */
export function verdictText(r: SepResult): string {
  if (r.ok) return '✓';
  return '✗ ' + r.problems.map((p) => `${KIND_LABEL[p.kind]} (line ${p.line}): ${p.message}`).join(' / ');
}

/** Check an entailment written A |- B, for tests and the chapter: every name of B not in A is existential. */
export function checkEntailment(a: string, b: string): Entailment {
  const A = parseAssertion(a), B = parseAssertion(b);
  const av = assertionVars(A);
  const ex = new Set([...assertionVars(B)].filter((x) => !av.has(x)));
  return entails({ pure: A.pure, heap: A.heap }, B, ex, new Names());
}

// ---------- Drawing a symbolic heap ----------

/** A box of a heap diagram: a cell or a list segment, with the variables that point to it. */
export interface HeapNode {
  atom: Atom;
  label: string;
  /** Program variables whose value is this address. */
  names: string[];
  /** Each field's value, and the node it points to, if any ('null' for null). */
  fields: { f: string; text: string; to?: number | 'null' }[];
  /** For a list segment: where it ends. */
  end?: { text: string; to?: number | 'null' };
  frame: boolean;
}

/** The boxes of a heap diagram, in rows: each row follows the pointers from a box that nothing points to. */
export function heapView(s: SState, vars: string[], frame: Atom[] = []): { nodes: HeapNode[]; rows: number[][]; pure: string[]; dangling: { name: string; text: string }[] } {
  const k = new Knowledge(s);
  const addrOf = (a: Atom) => (a.k === 'pt' ? a.addr : a.from);
  const target = (e: Expr): number | 'null' | undefined => {
    if (k.eqSimple(e, NULL)) return 'null';
    const i = s.heap.findIndex((a) => k.eqSimple(addrOf(a), e));
    return i >= 0 ? i : undefined;
  };
  const frameKeys = new Set(frame.map(printAtom));
  const nodes: HeapNode[] = s.heap.map((a) => ({
    atom: a,
    label: a.k === 'pt' ? printExpr(a.addr) : printAtom(a),
    names: k.namesOf(addrOf(a), vars),
    fields: a.k === 'pt' ? a.fields.map((fl) => { const t = target(fl.e!); return { f: fl.f, text: printExpr(fl.e!), ...(t !== undefined ? { to: t } : {}) }; }) : [],
    ...(a.k === 'lseg' ? { end: (() => { const t = target(a.to); return { text: printExpr(a.to), ...(t !== undefined ? { to: t } : {}) }; })() } : {}),
    frame: frameKeys.has(printAtom(a)),
  }));
  const next = (n: HeapNode): number | undefined => {
    const t = n.end?.to ?? n.fields.find((f) => f.f === 'next')?.to ?? (n.fields.length === 1 ? n.fields[0].to : undefined);
    return typeof t === 'number' ? t : undefined;
  };
  const pointedTo = new Set<number>();
  nodes.forEach((n, i) => { const t = next(n); if (t !== undefined && t !== i) pointedTo.add(t); });
  const placed = new Set<number>();
  const rows: number[][] = [];
  const chain = (i: number) => {
    const row: number[] = [];
    let j: number | undefined = i;
    while (j !== undefined && !placed.has(j)) { placed.add(j); row.push(j); j = next(nodes[j]); }
    rows.push(row);
  };
  nodes.forEach((_, i) => { if (!pointedTo.has(i) && !placed.has(i)) chain(i); });
  nodes.forEach((_, i) => { if (!placed.has(i)) chain(i); });
  // Variables that point nowhere in the heap: null, or a dangling address.
  const dangling: { name: string; text: string }[] = [];
  for (const x of vars) {
    if (nodes.some((n) => n.names.includes(x))) continue;
    if (k.eqSimple(v(x), NULL)) dangling.push({ name: x, text: 'null' });
  }
  return { nodes, rows, pure: s.pure.map((f) => printFormula(f)), dangling };
}

export { Names };
