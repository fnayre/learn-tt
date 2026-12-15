// Hoare logic (chapter 25): a small imperative language of integer variables, with procedures
// annotated by pre- and postconditions, loop invariants and variants. The verifier computes weakest
// preconditions backward through each body, turns each place where one assertion must imply another
// into a verification condition (VC), and proves each VC with a small decision procedure for linear
// integer arithmetic (Fourier–Motzkin, with products like i*i treated as unknowns of their own).
// When it can't prove a VC, it searches for a counterexample. There is also an interpreter, to run a
// procedure and check its annotations on one input.

// ---------- Syntax ----------

export type Expr =
  | { k: 'num'; n: number }
  | { k: 'var'; x: string }
  | { k: 'old'; x: string }
  | { k: 'add' | 'sub' | 'mul'; a: Expr; b: Expr }
  | { k: 'neg'; a: Expr };

export type CmpOp = '==' | '!=' | '<' | '<=' | '>' | '>=';

/** Where a piece of a specification comes from: what a goal that it becomes is about. */
export interface Origin { kind: 'ensures' | 'assert' | 'invariant' | 'variant-pos' | 'variant-dec'; line: number; loop?: number }

export type Formula =
  | { k: 'bool'; b: boolean }
  | { k: 'cmp'; op: CmpOp; a: Expr; b: Expr }
  | { k: 'not'; f: Formula }
  | { k: 'and' | 'or' | 'imp'; f: Formula; g: Formula }
  | { k: 'tag'; origin: Origin; f: Formula };

export interface Spec<T> { f: T; line: number }

export type Stmt =
  | { k: 'assign'; x: string; e: Expr; line: number }
  | { k: 'skip'; line: number }
  | { k: 'assert'; f: Formula; line: number }
  | { k: 'if'; c: Formula; then: Stmt[]; else: Stmt[]; line: number; elseLine?: number; endLine: number }
  | { k: 'while'; c: Formula; inv: Spec<Formula>[]; dec?: Spec<Expr>; body: Stmt[]; line: number; endLine: number };

export interface Proc {
  name: string; params: string[]; requires: Spec<Formula>[]; ensures: Spec<Formula>[];
  body: Stmt[]; line: number; endLine: number;
}
export interface HProgram { procs: Proc[] }

export class HoareError extends Error {
  constructor(message: string, readonly line: number) { super(message); }
}

export const HOARE_KEYWORDS = new Set(['proc', 'requires', 'ensures', 'invariant', 'decreases', 'while', 'if', 'else', 'assert', 'skip', 'true', 'false', 'old']);

// ---------- Lexer and parser ----------

interface Tok { t: 'id' | 'num' | 'op' | 'eof'; v: string; line: number }

const OPS = ['==>', ':=', '==', '!=', '<=', '>=', '&&', '||', '<', '>', '+', '-', '*', '(', ')', '{', '}', ';', ',', '!'];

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
    if (op) { toks.push({ t: 'op', v: op, line }); i += op.length; continue; }
    if (c === '=') throw new HoareError('unexpected =: write := to assign, and == to compare', line);
    throw new HoareError(`unexpected character ${c}`, line);
  }
  toks.push({ t: 'eof', v: 'end of input', line });
  return toks;
}

const CMP = new Set(['==', '!=', '<', '<=', '>', '>=']);

class Parser {
  private i = 0;
  /** Inside a statement's code (not a specification): old(x) is not allowed. */
  private inCode = false;
  private params: string[] = [];
  constructor(private toks: Tok[]) {}

  private peek(o = 0) { return this.toks[Math.min(this.i + o, this.toks.length - 1)]; }
  private next() { return this.toks[this.i++]; }
  private is(v: string) { const t = this.peek(); return (t.t === 'op' || t.t === 'id') && t.v === v; }
  private eat(v: string) { if (this.is(v)) { this.i++; return true; } return false; }
  private expect(v: string, what = v) {
    const t = this.peek();
    if (!this.eat(v)) throw new HoareError(`expected ${what}, found ${t.v}`, t.line);
    return t;
  }
  private ident(what: string) {
    const t = this.peek();
    if (t.t !== 'id' || HOARE_KEYWORDS.has(t.v)) throw new HoareError(`expected ${what}, found ${t.v}`, t.line);
    this.i++;
    return t.v;
  }

  program(): HProgram {
    const procs: Proc[] = [];
    while (this.peek().t !== 'eof') procs.push(this.proc());
    const seen = new Set<string>();
    for (const p of procs) {
      if (seen.has(p.name)) throw new HoareError(`a procedure named ${p.name} is already defined`, p.line);
      seen.add(p.name);
    }
    return { procs };
  }

  private proc(): Proc {
    const line = this.expect('proc', 'proc').line;
    const name = this.ident('a procedure name');
    this.expect('(');
    const params: string[] = [];
    if (!this.is(')')) {
      do {
        const x = this.ident('a parameter');
        if (params.includes(x)) throw new HoareError(`parameter ${x} appears twice`, this.peek(-1).line);
        params.push(x);
      } while (this.eat(','));
    }
    this.expect(')');
    this.params = params;
    const requires: Spec<Formula>[] = [], ensures: Spec<Formula>[] = [];
    for (;;) {
      const t = this.peek();
      if (this.eat('requires')) { requires.push({ f: this.formula(), line: t.line }); continue; }
      if (this.eat('ensures')) { ensures.push({ f: this.formula(), line: t.line }); continue; }
      break;
    }
    for (const r of requires) {
      const o = olds(r.f);
      if (o.length) throw new HoareError(`old(${o[0]}) in a precondition: there, ${o[0]} already has its initial value`, r.line);
    }
    const { stmts, endLine } = this.block();
    return { name, params, requires, ensures, body: stmts, line, endLine };
  }

  private block(): { stmts: Stmt[]; endLine: number } {
    this.expect('{', '{');
    const stmts: Stmt[] = [];
    while (!this.is('}')) {
      if (this.peek().t === 'eof') throw new HoareError('missing }', this.peek().line);
      stmts.push(this.stmt());
    }
    const endLine = this.next().line;
    return { stmts, endLine };
  }

  private code<T>(f: () => T): T {
    this.inCode = true;
    try { return f(); } finally { this.inCode = false; }
  }

  private stmt(): Stmt {
    const t = this.peek();
    if (this.eat('skip')) { this.expect(';'); return { k: 'skip', line: t.line }; }
    if (this.eat('assert')) { const f = this.formula(); this.expect(';'); return { k: 'assert', f, line: t.line }; }
    if (this.eat('if')) return this.ifRest(t.line);
    if (this.eat('while')) {
      const c = this.code(() => this.formula());
      const inv: Spec<Formula>[] = [];
      let dec: Spec<Expr> | undefined;
      for (;;) {
        const s = this.peek();
        if (this.eat('invariant')) { inv.push({ f: this.formula(), line: s.line }); continue; }
        if (this.eat('decreases')) {
          if (dec) throw new HoareError('a loop has at most one decreases clause', s.line);
          dec = { f: this.expr(), line: s.line };
          continue;
        }
        break;
      }
      const { stmts, endLine } = this.block();
      return { k: 'while', c, inv, ...(dec ? { dec } : {}), body: stmts, line: t.line, endLine };
    }
    if (t.t === 'id' && !HOARE_KEYWORDS.has(t.v)) {
      this.i++;
      if (!this.is(':=')) throw new HoareError(`expected := after ${t.v}`, this.peek().line);
      this.next();
      const e = this.code(() => this.expr());
      this.expect(';', '; at the end of the assignment');
      return { k: 'assign', x: t.v, e, line: t.line };
    }
    throw new HoareError(`expected a statement, found ${t.v}`, t.line);
  }

  private ifRest(line: number): Stmt {
    const c = this.code(() => this.formula());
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

  // Formulas: ==> (right), ||, &&, !, comparisons.
  formula(): Formula {
    const f = this.disj();
    if (this.eat('==>')) {
      if (this.inCode) throw new HoareError('==> can only be used in specifications', this.peek(-1).line);
      return { k: 'imp', f, g: this.formula() };
    }
    return f;
  }
  private disj(): Formula {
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
    return this.atomF();
  }
  private atomF(): Formula {
    const t = this.peek();
    if (this.eat('true')) return { k: 'bool', b: true };
    if (this.eat('false')) return { k: 'bool', b: false };
    if (this.is('(')) {
      // A parenthesized formula, unless it's the start of an arithmetic comparison like (x + 1) * 2 > y.
      const save = this.i;
      try {
        this.next();
        const f = this.formula();
        this.expect(')');
        const n = this.peek();
        if (!(n.t === 'op' && (CMP.has(n.v) || ['+', '-', '*'].includes(n.v)))) return f;
      } catch { /* fall through: read it as an expression */ }
      this.i = save;
    }
    const a = this.expr();
    const op = this.peek();
    if (op.t !== 'op' || !CMP.has(op.v)) throw new HoareError(`expected a comparison (==, !=, <, <=, >, >=) after ${printExpr(a)}, found ${op.v}`, op.line);
    this.next();
    const b = this.expr();
    const n = this.peek();
    if (n.t === 'op' && CMP.has(n.v)) throw new HoareError(`chained comparisons are not allowed: write a ${op.v} b && b ${n.v} c`, n.line);
    void t;
    return { k: 'cmp', op: op.v as CmpOp, a, b };
  }

  expr(): Expr {
    let a = this.term();
    for (;;) {
      if (this.eat('+')) a = { k: 'add', a, b: this.term() };
      else if (this.eat('-')) a = { k: 'sub', a, b: this.term() };
      else return a;
    }
  }
  private term(): Expr {
    let a = this.unary();
    while (this.eat('*')) a = { k: 'mul', a, b: this.unary() };
    return a;
  }
  private unary(): Expr {
    if (this.eat('-')) {
      const a = this.unary();
      return a.k === 'num' ? { k: 'num', n: -a.n } : { k: 'neg', a };
    }
    return this.atomE();
  }
  private atomE(): Expr {
    const t = this.peek();
    if (t.t === 'num') { this.i++; return { k: 'num', n: Number(t.v) }; }
    if (this.eat('(')) { const e = this.expr(); this.expect(')'); return e; }
    if (this.eat('old')) {
      if (this.inCode) throw new HoareError('old(…) can only be used in specifications', t.line);
      this.expect('(');
      const x = this.ident('a parameter');
      this.expect(')');
      if (!this.params.includes(x)) throw new HoareError(`old(${x}): ${x} is not a parameter of the procedure`, t.line);
      return { k: 'old', x };
    }
    if (t.t === 'id' && !HOARE_KEYWORDS.has(t.v)) { this.i++; return { k: 'var', x: t.v }; }
    throw new HoareError(`expected a number or a variable, found ${t.v}`, t.line);
  }
}

export function parseHoare(src: string): HProgram {
  return new Parser(lex(src)).program();
}

export function parseFormula(src: string): Formula {
  const p = new Parser(lex(src));
  const f = p.formula();
  return f;
}

export function tryParseHoare(src: string): { ok: true; program: HProgram } | { ok: false; error: HoareError } {
  try { return { ok: true, program: parseHoare(src) }; } catch (e) {
    if (e instanceof HoareError) return { ok: false, error: e };
    throw e;
  }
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

// ---------- Substitution and building formulas ----------

export function substExpr(e: Expr, x: string, r: Expr): Expr {
  switch (e.k) {
    case 'num': case 'old': return e;
    case 'var': return e.x === x ? r : e;
    case 'neg': return { k: 'neg', a: substExpr(e.a, x, r) };
    default: return { k: e.k, a: substExpr(e.a, x, r), b: substExpr(e.b, x, r) };
  }
}

/** Q[r/x]: replace every x in Q by r. */
export function subst(f: Formula, x: string, r: Expr): Formula {
  switch (f.k) {
    case 'bool': return f;
    case 'cmp': return { k: 'cmp', op: f.op, a: substExpr(f.a, x, r), b: substExpr(f.b, x, r) };
    case 'not': return { k: 'not', f: subst(f.f, x, r) };
    case 'tag': return { k: 'tag', origin: f.origin, f: subst(f.f, x, r) };
    default: return { k: f.k, f: subst(f.f, x, r), g: subst(f.g, x, r) };
  }
}

const TRUE: Formula = { k: 'bool', b: true };
const isTrue = (f: Formula) => strip(f).k === 'bool' && (strip(f) as { b: boolean }).b;
export const and = (f: Formula, g: Formula): Formula => (isTrue(f) ? g : isTrue(g) ? f : { k: 'and', f, g });
const imp = (f: Formula, g: Formula): Formula => (isTrue(g) ? TRUE : { k: 'imp', f, g });
const conjAll = (fs: Formula[]) => fs.reduce(and, TRUE);
const not = (f: Formula): Formula => ({ k: 'not', f });
const tag = (origin: Origin, f: Formula): Formula => ({ k: 'tag', origin, f });

function olds(f: Formula, out: string[] = []): string[] {
  const ex = (e: Expr) => {
    if (e.k === 'old') { if (!out.includes(e.x)) out.push(e.x); }
    else if (e.k === 'neg') ex(e.a);
    else if (e.k === 'add' || e.k === 'sub' || e.k === 'mul') { ex(e.a); ex(e.b); }
  };
  const go = (f: Formula): void => {
    switch (f.k) {
      case 'bool': return;
      case 'cmp': ex(f.a); ex(f.b); return;
      case 'not': case 'tag': go(f.f); return;
      default: go(f.f); go(f.g);
    }
  };
  go(f);
  return out;
}

// ---------- Weakest preconditions, the proof outline, and verification conditions ----------

/** The name of a loop variant's value at the start of an iteration. */
export const V0 = 'v₀';

export type VCKind = 'entry' | 'preserve' | 'exit';
export interface VC { id: number; kind: VCKind; line: number; hyps: Formula[]; concl: Formula; loop?: number }

/** One line of a proof outline: a line of code, or an assertion { P } that holds at that point. */
export interface OutlineLine {
  kind: 'code' | 'cond';
  text: string;
  depth: number;
  /** For an assertion: the VC that says the assertion just above implies this one (an arrow ⇒). */
  vc?: number;
  /** What this assertion is, like "precondition" or "invariant". */
  note?: string;
  line?: number;
}

const formulaVars = (f: Formula, out = new Set<string>()) => {
  const ex = (e: Expr) => {
    if (e.k === 'var') out.add(e.x);
    else if (e.k === 'old') out.add(`old(${e.x})`);
    else if (e.k === 'neg') ex(e.a);
    else if (e.k !== 'num') { ex(e.a); ex(e.b); }
  };
  const go = (f: Formula): void => {
    switch (f.k) {
      case 'bool': return;
      case 'cmp': ex(f.a); ex(f.b); return;
      case 'not': case 'tag': go(f.f); return;
      default: go(f.f); go(f.g);
    }
  };
  go(f);
  return out;
};

class WP {
  vcs: VC[] = [];

  private vc(kind: VCKind, line: number, hyps: Formula[], concl: Formula, loop?: number) {
    const id = this.vcs.length;
    this.vcs.push({ id, kind, line, hyps, concl, ...(loop !== undefined ? { loop } : {}) });
    return id;
  }

  /** The precondition of a statement for postcondition q, with the outline lines of the statement. */
  stmt(s: Stmt, q: Formula, depth: number): { pre: Formula; lines: OutlineLine[]; postVc?: number } {
    switch (s.k) {
      case 'skip': return { pre: q, lines: [{ kind: 'code', text: 'skip;', depth, line: s.line }] };
      case 'assign': return { pre: subst(q, s.x, s.e), lines: [{ kind: 'code', text: `${s.x} := ${printExpr(s.e)};`, depth, line: s.line }] };
      case 'assert': {
        const a = tag({ kind: 'assert', line: s.line }, s.f);
        return { pre: and(a, q), lines: [{ kind: 'code', text: `assert ${printFormula(s.f)};`, depth, line: s.line }] };
      }
      case 'if': {
        const t = this.seq(s.then, q, depth + 1), e = this.seq(s.else, q, depth + 1);
        const pre = and(imp(s.c, t.pre), imp(not(s.c), e.pre));
        const lines: OutlineLine[] = [
          { kind: 'code', text: `if ${printFormula(s.c)} {`, depth, line: s.line },
          { kind: 'cond', text: printFormula(t.pre), depth: depth + 1 },
          ...t.lines,
          { kind: 'cond', text: printFormula(q), depth: depth + 1, ...(t.postVc !== undefined ? { vc: t.postVc } : {}) },
          { kind: 'code', text: '} else {', depth, ...(s.elseLine ? { line: s.elseLine } : {}) },
          { kind: 'cond', text: printFormula(e.pre), depth: depth + 1 },
          ...e.lines,
          ...(s.else.length ? [{ kind: 'cond', text: printFormula(q), depth: depth + 1, ...(e.postVc !== undefined ? { vc: e.postVc } : {}) } as OutlineLine] : []),
          { kind: 'code', text: '}', depth, line: s.endLine },
        ];
        return { pre, lines };
      }
      case 'while': {
        const inv = conjAll(s.inv.map((i) => tag({ kind: 'invariant', line: i.line, loop: s.line }, i.f)));
        let bodyPost = inv, hyps = [inv, s.c];
        let extra: Formula = TRUE;
        if (s.dec) {
          const d = s.dec.f;
          bodyPost = and(inv, tag({ kind: 'variant-dec', line: s.dec.line, loop: s.line }, { k: 'cmp', op: '<', a: d, b: { k: 'var', x: V0 } }));
          hyps = [inv, s.c, { k: 'cmp', op: '==', a: { k: 'var', x: V0 }, b: d }];
          extra = tag({ kind: 'variant-pos', line: s.dec.line, loop: s.line }, { k: 'cmp', op: '>=', a: d, b: { k: 'num', n: 0 } });
        }
        const b = this.seq(s.body, bodyPost, depth + 1);
        const bodyPre = and(extra, b.pre);
        const pv = this.vc('preserve', s.line, hyps, bodyPre, s.line);
        const ev = this.vc('exit', s.line, [inv, not(s.c)], q, s.line);
        const lines: OutlineLine[] = [
          { kind: 'code', text: `while ${printFormula(s.c)}`, depth, line: s.line },
          ...s.inv.map((i): OutlineLine => ({ kind: 'code', text: `invariant ${printFormula(i.f)}`, depth: depth + 1, line: i.line })),
          ...(s.dec ? [{ kind: 'code', text: `decreases ${printExpr(s.dec.f)}`, depth: depth + 1, line: s.dec.line } as OutlineLine] : []),
          { kind: 'code', text: '{', depth },
          { kind: 'cond', text: printFormula(conjAll(hyps)), depth: depth + 1, note: 'invariant, and the condition holds' },
          { kind: 'cond', text: printFormula(bodyPre), depth: depth + 1, vc: pv },
          ...b.lines,
          { kind: 'cond', text: printFormula(bodyPost), depth: depth + 1, ...(b.postVc !== undefined ? { vc: b.postVc } : {}), note: s.dec ? 'invariant, and the variant went down' : 'invariant' },
          { kind: 'code', text: '}', depth, line: s.endLine },
          { kind: 'cond', text: printFormula(and(inv, not(s.c))), depth, note: 'invariant, and the condition is false' },
        ];
        return { pre: inv, lines, postVc: ev };
      }
    }
  }

  /** A sequence: an assertion between each two statements. The first statement's own lines come first. */
  seq(ss: Stmt[], q: Formula, depth: number): { pre: Formula; lines: OutlineLine[]; postVc?: number } {
    let cur = q;
    let lines: OutlineLine[] = [];
    let postVc: number | undefined;
    for (let i = ss.length - 1; i >= 0; i--) {
      const r = this.stmt(ss[i], cur, depth);
      if (i === ss.length - 1) { lines = r.lines; postVc = r.postVc; }
      else lines = [...r.lines, { kind: 'cond', text: printFormula(cur), depth, ...(r.postVc !== undefined ? { vc: r.postVc } : {}) }, ...lines];
      cur = r.pre;
    }
    return { pre: cur, lines, ...(postVc !== undefined ? { postVc } : {}) };
  }
}

/** wp(c, Q) for a list of statements, ignoring the side conditions of loops. */
export function wp(ss: Stmt[], q: Formula): Formula {
  return new WP().seq(ss, q, 0).pre;
}

// ---------- Goals: each VC split into conjuncts ----------

export type Status = 'proved' | 'failed' | 'unknown';
export interface Goal {
  vc: number; hyps: Formula[]; goal: Formula; origin?: Origin; label: string; line: number;
  status: Status; cex?: [string, number][];
}

function split(f: Formula, hyps: Formula[], origin: Origin | undefined, out: { hyps: Formula[]; goal: Formula; origin?: Origin }[]) {
  switch (f.k) {
    case 'tag': split(f.f, hyps, f.origin, out); return;
    case 'and': split(f.f, hyps, origin, out); split(f.g, hyps, origin, out); return;
    case 'imp': split(f.g, [...hyps, f.f], origin, out); return;
    case 'bool': if (f.b) return; break;
  }
  out.push({ hyps, goal: f, ...(origin ? { origin } : {}) });
}

function labelOf(o: Origin | undefined, vc: VC): string {
  if (!o) return vc.kind === 'exit' ? 'what follows the loop' : 'goal';
  switch (o.kind) {
    case 'ensures': return `postcondition (line ${o.line})`;
    case 'assert': return `assertion (line ${o.line})`;
    case 'invariant': return vc.kind === 'preserve' && vc.loop === o.loop
      ? `the loop body preserves the invariant (line ${o.line})`
      : `the invariant holds when the loop starts (line ${o.line})`;
    case 'variant-pos': return `the variant is ≥ 0 when the body runs (line ${o.line})`;
    case 'variant-dec': return `the body decreases the variant (line ${o.line})`;
  }
}

/** The goal's hypotheses, one conjunct each, with true dropped. */
export function flatHyps(hyps: Formula[]): Formula[] {
  const out: Formula[] = [];
  const go = (f: Formula) => {
    f = strip(f);
    if (f.k === 'and') { go(f.f); go(f.g); } else if (!(f.k === 'bool' && f.b)) out.push(f);
  };
  hyps.forEach(go);
  return out;
}

// ---------- Deciding a goal ----------

/** A polynomial: monomial (sorted variable names joined by *, '' for the constant) → coefficient. */
type Poly = Map<string, number>;

const monoMul = (a: string, b: string) => (a === '' ? b : b === '' ? a : [...a.split('*'), ...b.split('*')].sort().join('*'));
function padd(p: Poly, q: Poly, s = 1): Poly {
  const r = new Map(p);
  for (const [m, c] of q) {
    const v = (r.get(m) ?? 0) + s * c;
    if (v === 0) r.delete(m); else r.set(m, v);
  }
  return r;
}
function pmul(p: Poly, q: Poly): Poly {
  let r: Poly = new Map();
  for (const [m1, c1] of p) for (const [m2, c2] of q) r = padd(r, new Map([[monoMul(m1, m2), c1 * c2]]));
  return r;
}
const pscale = (p: Poly, c: number): Poly => (c === 0 ? new Map() : new Map([...p].map(([m, v]) => [m, v * c])));
const pconst = (n: number): Poly => (n === 0 ? new Map() : new Map([['', n]]));

function poly(e: Expr): Poly {
  switch (e.k) {
    case 'num': return pconst(e.n);
    case 'var': return new Map([[e.x, 1]]);
    case 'old': return new Map([[`old(${e.x})`, 1]]);
    case 'neg': return pscale(poly(e.a), -1);
    case 'add': return padd(poly(e.a), poly(e.b));
    case 'sub': return padd(poly(e.a), poly(e.b), -1);
    case 'mul': return pmul(poly(e.a), poly(e.b));
  }
}

/** p = 0, or p ≤ 0. */
interface Cons { p: Poly; eq: boolean }

/** A formula in negation normal form, its atoms turned into constraints; the result is a DNF. */
function dnf(f: Formula, neg: boolean, limit: number): Cons[][] | null {
  f = strip(f);
  switch (f.k) {
    case 'bool': return f.b !== neg ? [[]] : [];
    case 'not': return dnf(f.f, !neg, limit);
    case 'imp': return dnf({ k: 'or', f: { k: 'not', f: f.f }, g: f.g }, neg, limit);
    case 'and': case 'or': {
      const conj = (f.k === 'and') !== neg;
      const a = dnf(f.f, neg, limit), b = dnf(f.g, neg, limit);
      if (!a || !b) return null;
      if (!conj) return [...a, ...b];
      if (a.length * b.length > limit) return null;
      const out: Cons[][] = [];
      for (const x of a) for (const y of b) out.push([...x, ...y]);
      return out;
    }
    case 'cmp': {
      const op = neg ? ({ '==': '!=', '!=': '==', '<': '>=', '<=': '>', '>': '<=', '>=': '<' } as const)[f.op] : f.op;
      const d = padd(poly(f.a), poly(f.b), -1); // a - b
      const one = pconst(1);
      switch (op) {
        case '==': return [[{ p: d, eq: true }]];
        case '<=': return [[{ p: d, eq: false }]];
        case '<': return [[{ p: padd(d, one), eq: false }]];
        case '>=': return [[{ p: pscale(d, -1), eq: false }]];
        case '>': return [[{ p: padd(pscale(d, -1), one), eq: false }]];
        case '!=': return [[{ p: padd(d, one), eq: false }], [{ p: padd(pscale(d, -1), one), eq: false }]];
      }
    }
  }
  return null;
}

const gcd = (a: number, b: number): number => { a = Math.abs(a); b = Math.abs(b); while (b) [a, b] = [b, a % b]; return a; };
const key = (c: Cons) => `${c.eq ? '=' : '≤'}${[...c.p].sort(([a], [b]) => (a < b ? -1 : 1)).map(([m, v]) => `${v}${m}`).join(',')}`;

/** Normalize: divide by the gcd of the coefficients, rounding the constant for integers. 'unsat', 'trivial' or the constraint. */
function norm(c: Cons): Cons | 'unsat' | 'trivial' {
  const k = c.p.get('') ?? 0;
  const vars = [...c.p].filter(([m]) => m !== '');
  if (!vars.length) return (c.eq ? k === 0 : k <= 0) ? 'trivial' : 'unsat';
  const g = vars.reduce((g, [, v]) => gcd(g, v), 0);
  if (g === 1) return c;
  if (c.eq) {
    if (k % g !== 0) return 'unsat';
    return { p: new Map([...c.p].map(([m, v]) => [m, v / g])), eq: true };
  }
  // Σ a x + k ≤ 0 with integers: Σ (a/g) x + ceil(k/g) ≤ 0.
  const p: Poly = new Map(vars.map(([m, v]) => [m, v / g]));
  const kk = Math.ceil(k / g);
  if (kk !== 0) p.set('', kk);
  return { p, eq: false };
}

const BIG = 2 ** 40;

/** Is this conjunction of constraints unsatisfiable over the integers? true: yes for sure; false: don't know. */
function refute(input: Cons[]): boolean {
  let cs: Cons[] = [];
  const add = (list: Cons[], c: Cons): boolean => {
    const n = norm(c);
    if (n === 'unsat') return true;
    if (n !== 'trivial') list.push(n);
    return false;
  };
  for (const c of input) if (add(cs, c)) return true;

  // 1. Equalities: from opposite inequalities (p ≤ 0 and -p ≤ 0), and solved for a variable of
  //    coefficient ±1, substituted as polynomials (so that i = n also turns i*i into n*n).
  for (let round = 0; round < 50; round++) {
    const byKey = new Map(cs.map((c) => [key(c), c]));
    let changed = false;
    for (const c of cs) {
      if (c.eq || !byKey.has(key(c))) continue;
      const opp = key({ p: pscale(c.p, -1), eq: false });
      if (byKey.has(opp)) {
        byKey.delete(opp);
        byKey.delete(key(c));
        byKey.set(key({ p: c.p, eq: true }), { p: c.p, eq: true });
        changed = true;
      }
    }
    cs = [...byKey.values()];
    const eq = cs.find((c) => c.eq && [...c.p].some(([m, v]) => Math.abs(v) === 1 && m !== '' && !m.includes('*') && ![...c.p.keys()].some((o) => o !== m && o.split('*').includes(m))));
    if (!eq) { if (!changed) break; continue; }
    const [x, a] = [...eq.p].find(([m, v]) => Math.abs(v) === 1 && m !== '' && !m.includes('*') && ![...eq.p.keys()].some((o) => o !== m && o.split('*').includes(m)))!;
    // a x + rest = 0  ⇒  x = -rest / a = -a * rest (a = ±1).
    const rest = new Map(eq.p); rest.delete(x);
    const sol = pscale(rest, -a);
    const next: Cons[] = [];
    for (const c of cs) {
      if (c === eq) continue;
      if (add(next, { p: substPoly(c.p, x, sol), eq: c.eq })) return true;
    }
    cs = next;
  }

  // 2. Fourier–Motzkin over the monomials, each one an unknown of its own.
  let ineqs: Cons[] = [];
  for (const c of cs) {
    if (c.eq) { if (add(ineqs, { p: c.p, eq: false }) || add(ineqs, { p: pscale(c.p, -1), eq: false })) return true; }
    else ineqs.push(c);
  }
  for (let step = 0; step < 60; step++) {
    const seen = new Map(ineqs.map((c) => [key(c), c]));
    ineqs = [...seen.values()];
    const vars = new Set<string>();
    for (const c of ineqs) for (const m of c.p.keys()) if (m !== '') vars.add(m);
    if (!vars.size) return false;
    let best = '', bestCost = Infinity;
    for (const v of vars) {
      const pos = ineqs.filter((c) => (c.p.get(v) ?? 0) > 0).length, neg = ineqs.filter((c) => (c.p.get(v) ?? 0) < 0).length;
      const cost = pos * neg - pos - neg;
      if (cost < bestCost) { best = v; bestCost = cost; }
    }
    const pos = ineqs.filter((c) => (c.p.get(best) ?? 0) > 0), neg = ineqs.filter((c) => (c.p.get(best) ?? 0) < 0);
    const next = ineqs.filter((c) => !c.p.has(best));
    for (const p of pos) for (const n of neg) {
      const a = p.p.get(best)!, b = -n.p.get(best)!;
      const comb = padd(pscale(p.p, b), pscale(n.p, a));
      if ([...comb.values()].some((v) => Math.abs(v) > BIG)) return false;
      if (add(next, { p: comb, eq: false })) return true;
    }
    if (next.length > 400) return false;
    ineqs = next;
  }
  return false;
}

function substPoly(p: Poly, x: string, r: Poly): Poly {
  let out: Poly = new Map();
  for (const [m, c] of p) {
    const parts = m === '' ? [] : m.split('*');
    let term: Poly = pconst(c);
    for (const v of parts) term = pmul(term, v === x ? r : new Map([[v, 1]]));
    out = padd(out, term);
  }
  return out;
}

// ---------- Evaluation, and counterexamples ----------

export type Env = Map<string, number>;

export function evalExpr(e: Expr, env: Env, old?: Env): number {
  switch (e.k) {
    case 'num': return e.n;
    case 'var': {
      const v = env.get(e.x);
      if (v === undefined) throw new RunError(`${e.x} is read before it is assigned`);
      return v;
    }
    case 'old': return (old ?? env).get(e.x)!;
    case 'neg': return -evalExpr(e.a, env, old);
    case 'add': return evalExpr(e.a, env, old) + evalExpr(e.b, env, old);
    case 'sub': return evalExpr(e.a, env, old) - evalExpr(e.b, env, old);
    case 'mul': return evalExpr(e.a, env, old) * evalExpr(e.b, env, old);
  }
}

export function evalFormula(f: Formula, env: Env, old?: Env): boolean {
  switch (f.k) {
    case 'bool': return f.b;
    case 'tag': return evalFormula(f.f, env, old);
    case 'not': return !evalFormula(f.f, env, old);
    case 'and': return evalFormula(f.f, env, old) && evalFormula(f.g, env, old);
    case 'or': return evalFormula(f.f, env, old) || evalFormula(f.g, env, old);
    case 'imp': return !evalFormula(f.f, env, old) || evalFormula(f.g, env, old);
    case 'cmp': {
      const a = evalExpr(f.a, env, old), b = evalExpr(f.b, env, old);
      switch (f.op) {
        case '==': return a === b; case '!=': return a !== b;
        case '<': return a < b; case '<=': return a <= b;
        case '>': return a > b; case '>=': return a >= b;
      }
    }
  }
}

/** The formula with old(x) read as a variable named "old(x)", for evaluating a goal. */
function evalGoal(f: Formula, env: Env): boolean {
  const old = new Map([...env].filter(([k]) => k.startsWith('old(')).map(([k, v]) => [k.slice(4, -1), v]));
  return evalFormula(f, env, old);
}

/** Search small integers for values that make the hypotheses true and the goal false. */
function counterexample(f: Formula): [string, number][] | undefined {
  const vars = [...formulaVars(f)].sort();
  const test = (vals: number[]) => {
    const env: Env = new Map(vars.map((v, i) => [v, vals[i]]));
    try { return evalGoal(f, env); } catch { return false; }
  };
  if (!vars.length) return test([]) ? [] : undefined;
  // Small values first: all combinations with |v| ≤ r, for growing r, while that's cheap.
  const maxR = vars.length <= 2 ? 12 : vars.length === 3 ? 6 : vars.length === 4 ? 3 : 0;
  for (let r = 0; r <= maxR; r++) {
    const vals = new Array(vars.length).fill(-r);
    for (;;) {
      if (vals.some((v) => Math.abs(v) === r) && test(vals)) return vars.map((v, i) => [v, vals[i]]);
      let i = 0;
      while (i < vals.length && vals[i] === r) { vals[i] = -r; i++; }
      if (i === vals.length) break;
      vals[i]++;
    }
  }
  // Then random values, from a fixed seed.
  let seed = 12345;
  const rnd = (n: number) => { seed = (seed * 1103515245 + 12345) % 2147483648; return seed % n; };
  for (let t = 0; t < 4000; t++) {
    const range = t < 2000 ? 8 : 40;
    const vals = vars.map(() => rnd(2 * range + 1) - range);
    if (test(vals)) return vars.map((v, i) => [v, vals[i]]);
  }
  return undefined;
}

/** Decide hyps ⟹ goal over the integers: proved, failed (with a counterexample), or unknown. */
export function decide(hyps: Formula[], goal: Formula): { status: Status; cex?: [string, number][] } {
  const f = conjAll([...hyps.map(strip), not(strip(goal))]);
  const d = dnf(f, false, 4096);
  if (d && d.every((c) => refute(c))) return { status: 'proved' };
  const cex = counterexample(f);
  return cex ? { status: 'failed', cex } : { status: 'unknown' };
}

// ---------- Verifying a program ----------

export interface ProcResult {
  proc: Proc;
  vcs: VC[];
  goals: Goal[];
  ok: boolean;
  /** Every loop has a decreases clause: total correctness. */
  total: boolean;
  outline: OutlineLine[];
}

function loops(ss: Stmt[]): Extract<Stmt, { k: 'while' }>[] {
  const out: Extract<Stmt, { k: 'while' }>[] = [];
  for (const s of ss) {
    if (s.k === 'while') { out.push(s, ...loops(s.body)); }
    if (s.k === 'if') out.push(...loops(s.then), ...loops(s.else));
  }
  return out;
}

export function verifyProc(p: Proc): ProcResult {
  const w = new WP();
  const post = conjAll(p.ensures.map((e) => tag({ kind: 'ensures', line: e.line }, e.f)));
  const body = w.seq(p.body, post, 1);
  const pre = conjAll(p.requires.map((r) => r.f));
  const oldNames = new Set<string>();
  for (const e of p.ensures) olds(e.f, []).forEach((x) => oldNames.add(x));
  for (const v of w.vcs) [...v.hyps, v.concl].forEach((f) => olds(f, []).forEach((x) => oldNames.add(x)));
  olds(body.pre).forEach((x) => oldNames.add(x));
  const oldEqs: Formula[] = [...oldNames].sort().map((x) => ({ k: 'cmp', op: '==', a: { k: 'old', x }, b: { k: 'var', x } }));
  const entry = w.vcs.length;
  w.vcs.push({ id: entry, kind: 'entry', line: p.line, hyps: [pre, ...oldEqs], concl: body.pre });
  const outline: OutlineLine[] = [
    { kind: 'code', text: `proc ${p.name}(${p.params.join(', ')})`, depth: 0, line: p.line },
    { kind: 'cond', text: printFormula(pre), depth: 1, note: 'precondition' },
    { kind: 'cond', text: printFormula(body.pre), depth: 1, vc: entry },
    ...body.lines,
    { kind: 'cond', text: printFormula(post), depth: 1, ...(body.postVc !== undefined ? { vc: body.postVc } : {}), note: 'postcondition' },
  ];
  // The entry VC comes first in the list of goals, then the loops' in order.
  const order = [w.vcs[entry], ...w.vcs.slice(0, entry)];
  const goals: Goal[] = [];
  for (const v of order) {
    const parts: { hyps: Formula[]; goal: Formula; origin?: Origin }[] = [];
    split(v.concl, v.hyps, undefined, parts);
    for (const g of parts) {
      const r = decide(g.hyps, g.goal);
      const line = g.origin?.line ?? v.line;
      goals.push({ vc: v.id, hyps: g.hyps, goal: g.goal, ...(g.origin ? { origin: g.origin } : {}), label: labelOf(g.origin, v), line, status: r.status, ...(r.cex ? { cex: r.cex } : {}) });
    }
  }
  return { proc: p, vcs: w.vcs, goals, ok: goals.every((g) => g.status === 'proved'), total: loops(p.body).every((l) => l.dec), outline };
}

export const verifyProgram = (prog: HProgram) => prog.procs.map(verifyProc);
export const verifySource = (src: string) => verifyProgram(parseHoare(src));

/** One-line verdicts, for tests: name → ✓ or ✗ with failing goals. */
export function verdictText(r: ProcResult): string {
  if (r.ok) return r.total ? '✓' : '✓ partial';
  return '✗ ' + r.goals.filter((g) => g.status !== 'proved')
    .map((g) => `${g.label}: ${printFormula(g.goal)}${g.cex ? ` fails for ${g.cex.map(([x, v]) => `${x} = ${v}`).join(', ')}` : ' (unknown)'}`).join(' / ');
}

/** The status of a VC: proved when all its goals are. */
export function vcStatus(r: ProcResult, vc: number): Status {
  const gs = r.goals.filter((g) => g.vc === vc);
  return gs.every((g) => g.status === 'proved') ? 'proved' : gs.some((g) => g.status === 'failed') ? 'failed' : 'unknown';
}

/** The outline as text, for tests: assertions in braces, ⇒ ✓/✗ before an implied assertion. */
export function outlineText(r: ProcResult): string[] {
  return r.outline.map((l) => {
    const ind = '  '.repeat(l.depth);
    if (l.kind === 'code') return ind + l.text;
    const arrow = l.vc !== undefined ? `⇒ ${vcStatus(r, l.vc) === 'proved' ? '✓' : '✗'} ` : '';
    return `${ind}${arrow}{ ${l.text} }`;
  });
}

// ---------- Running ----------

export class RunError extends Error {}

export interface TraceRow { line: number; text: string; depth: number; env: [string, number][]; note?: string; bad?: boolean }
export interface RunResult { rows: TraceRow[]; outcome: 'ok' | 'pre' | 'failed' | 'error' | 'steps'; message: string; vars: string[] }

/** Run a procedure on the given arguments, checking its annotations as it goes. */
export function runProc(p: Proc, args: Map<string, number>, maxSteps = 2000): RunResult {
  const env: Env = new Map(p.params.map((x) => [x, args.get(x) ?? 0]));
  const old: Env = new Map(env);
  const rows: TraceRow[] = [];
  const vars: string[] = [...p.params];
  let steps = 0;
  const snap = () => { for (const k of env.keys()) if (!vars.includes(k)) vars.push(k); return [...env]; };
  const row = (line: number, text: string, depth: number, note?: string, bad?: boolean) =>
    rows.push({ line, text, depth, env: snap(), ...(note ? { note } : {}), ...(bad ? { bad } : {}) });
  class Stop extends Error { constructor(readonly outcome: RunResult['outcome'], msg: string) { super(msg); } }
  const check = (specs: Spec<Formula>[], what: string, line: number, text: string, depth: number) => {
    for (const s of specs) {
      if (!evalFormula(s.f, env, old)) {
        row(line, text, depth, `✗ ${what} ${printFormula(s.f)} is false`, true);
        throw new Stop('failed', `the ${what} on line ${s.line} is false`);
      }
    }
  };
  const exec = (ss: Stmt[], depth: number): void => {
    for (const s of ss) {
      if (++steps > maxSteps) throw new Stop('steps', `stopped after ${maxSteps} steps: the program may not terminate`);
      switch (s.k) {
        case 'skip': row(s.line, 'skip;', depth); break;
        case 'assign': env.set(s.x, evalExpr(s.e, env, old)); row(s.line, `${s.x} := ${printExpr(s.e)};`, depth); break;
        case 'assert':
          if (!evalFormula(s.f, env, old)) { row(s.line, `assert ${printFormula(s.f)};`, depth, '✗ the assertion is false', true); throw new Stop('failed', `the assertion on line ${s.line} is false`); }
          row(s.line, `assert ${printFormula(s.f)};`, depth, 'holds');
          break;
        case 'if': {
          const c = evalFormula(s.c, env, old);
          row(s.line, `if ${printFormula(s.c)}`, depth, c ? 'true: then' : 'false: else');
          exec(c ? s.then : s.else, depth + 1);
          break;
        }
        case 'while': {
          const text = `while ${printFormula(s.c)}`;
          for (let it = 0; ; it++) {
            check(s.inv, 'invariant', s.line, text, depth);
            const c = evalFormula(s.c, env, old);
            let v: number | undefined;
            if (s.dec) {
              v = evalExpr(s.dec.f, env, old);
              if (c && v < 0) { row(s.line, text, depth, `✗ the variant ${printExpr(s.dec.f)} = ${v} is negative`, true); throw new Stop('failed', `the variant on line ${s.dec.line} is negative`); }
            }
            const inv = s.inv.length ? 'invariant holds, ' : '';
            const vn = s.dec && c ? `, variant ${printExpr(s.dec.f)} = ${v}` : '';
            row(s.line, text, depth, `${inv}${c ? `condition true: iteration ${it + 1}` : 'condition false: exit'}${vn}`);
            if (!c) break;
            if (++steps > maxSteps) throw new Stop('steps', `stopped after ${maxSteps} steps: the program may not terminate`);
            exec(s.body, depth + 1);
            if (s.dec && v !== undefined) {
              const w = evalExpr(s.dec.f, env, old);
              if (w >= v) { row(s.endLine, '}', depth, `✗ the variant ${printExpr(s.dec.f)} went from ${v} to ${w}: it didn't decrease`, true); throw new Stop('failed', `the variant on line ${s.dec.line} didn't decrease`); }
            }
          }
          break;
        }
      }
    }
  };
  try {
    const header = `proc ${p.name}(${p.params.join(', ')})`;
    for (const r of p.requires) {
      if (!evalFormula(r.f, env, old)) {
        row(p.line, header, 0, `the precondition ${printFormula(r.f)} is false`, true);
        return { rows, outcome: 'pre', message: 'The precondition is false for these arguments: the procedure promises nothing, so there is nothing to check.', vars };
      }
    }
    row(p.line, header, 0, p.requires.length ? 'precondition holds' : undefined);
    exec(p.body, 1);
    check(p.ensures, 'postcondition', p.endLine, '}', 0);
    row(p.endLine, '}', 0, p.ensures.length ? 'postcondition holds' : undefined);
    return { rows, outcome: 'ok', message: p.ensures.length ? 'Every annotation held on this run.' : 'The run ended.', vars };
  } catch (e) {
    if (e instanceof Stop) return { rows, outcome: e.outcome, message: e.message, vars };
    if (e instanceof RunError) return { rows, outcome: 'error', message: e.message, vars };
    throw e;
  }
}

export function parseArgs(text: string): Map<string, number> {
  const m = new Map<string, number>();
  for (const part of text.split(/[,;\s]+(?=[A-Za-z_])/)) {
    const r = /^\s*([A-Za-z_][A-Za-z0-9_]*)\s*=\s*(-?\d+)\s*$/.exec(part);
    if (r) m.set(r[1], Number(r[2]));
  }
  return m;
}
