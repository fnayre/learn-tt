// The linear λ-calculus (chapter 23): a language of its own, with the connectives of intuitionistic
// linear logic (⊸, ⊗, 1, &, ⊕, !), Bool, and uninterpreted atomic types.
//
// Contexts come in two parts, as in Barber's dual intuitionistic linear logic: Γ holds unrestricted
// variables (bound by `let !x`), which may be used any number of times; Δ holds linear variables
// (bound by λ, let and case), which, in the linear discipline, must be used exactly once. The checker
// is parameterized by which structural rules it allows on Δ: weakening (a variable may go unused),
// contraction (a variable may be used more than once), both (the STLC) or neither (linear types).
// Each use of a structural rule is a node of the derivation, so that the reader sees where the STLC
// used them silently.

// ---------- syntax ----------

export type LType =
  | { tag: 'Atom'; name: string }
  | { tag: 'Unit' }
  | { tag: 'Bool' }
  | { tag: 'Lolli'; from: LType; to: LType }
  | { tag: 'Tensor'; left: LType; right: LType }
  | { tag: 'With'; left: LType; right: LType }
  | { tag: 'Plus'; left: LType; right: LType }
  | { tag: 'Bang'; arg: LType };

export type LTerm =
  | { tag: 'Var'; name: string }
  | { tag: 'Lam'; param: string; ann: LType; body: LTerm }
  | { tag: 'App'; fn: LTerm; arg: LTerm }
  | { tag: 'Pair'; fst: LTerm; snd: LTerm }
  | { tag: 'LetPair'; x: string; y: string; value: LTerm; body: LTerm }
  | { tag: 'Unit' }
  | { tag: 'LetUnit'; value: LTerm; body: LTerm }
  | { tag: 'With'; fst: LTerm; snd: LTerm }
  | { tag: 'Fst'; arg: LTerm }
  | { tag: 'Snd'; arg: LTerm }
  | { tag: 'Inl'; arg: LTerm; ann: LType }
  | { tag: 'Inr'; arg: LTerm; ann: LType }
  | { tag: 'Case'; scrut: LTerm; lx: string; left: LTerm; rx: string; right: LTerm }
  | { tag: 'Bang'; arg: LTerm }
  | { tag: 'LetBang'; x: string; value: LTerm; body: LTerm }
  | { tag: 'Let'; x: string; value: LTerm; body: LTerm }
  | { tag: 'True' }
  | { tag: 'False' }
  | { tag: 'If'; cond: LTerm; then: LTerm; else: LTerm };

export interface LItem {
  kind: 'axiom' | 'let' | 'main';
  name?: string;
  /** The declared type: an axiom's, or a definition's signature. */
  type?: LType;
  term?: LTerm;
  line: number;
}

export interface LProgram { items: LItem[] }

// ---------- printing ----------

const BIN: Record<string, string> = { Lolli: ' ⊸ ', Tensor: ' ⊗ ', With: ' & ', Plus: ' ⊕ ' };

/** A type in linear logic's notation. A binary connective inside a different one gets parentheses; ⊸ associates to the right. */
export function printType(T: LType): string {
  switch (T.tag) {
    case 'Atom': return T.name;
    case 'Unit': return 'Unit';
    case 'Bool': return 'Bool';
    case 'Bang': {
      const a = printType(T.arg);
      return T.arg.tag === 'Lolli' || T.arg.tag === 'Tensor' || T.arg.tag === 'With' || T.arg.tag === 'Plus' ? `!(${a})` : `!${a}`;
    }
    case 'Lolli': return sub(T.from, 'Lolli') + BIN.Lolli + printType(T.to);
    default: {
      const l = T.left, r = T.right;
      return sub(l, T.tag) + BIN[T.tag] + sub(r, T.tag);
    }
  }
}

/** An operand of a binary connective: ⊗, & and ⊕ inside ⊸ need no parentheses (⊸ binds loosest); inside each other, they do. */
function sub(T: LType, parent: string): string {
  const s = printType(T);
  if (T.tag === 'Lolli') return `(${s})`;
  if ((T.tag === 'Tensor' || T.tag === 'With' || T.tag === 'Plus') && parent !== 'Lolli') return `(${s})`;
  return s;
}

/** Precedence: 0 binders (λ, let, case, if), 1 application and fst/snd/inl/inr, 2 atoms and !t. */
export function printTerm(t: LTerm, prec = 0): string {
  const paren = (s: string, p: number) => p < prec ? `(${s})` : s;
  switch (t.tag) {
    case 'Var': return t.name;
    case 'Unit': return '()';
    case 'True': return 'true';
    case 'False': return 'false';
    case 'Pair': return `(${printTerm(t.fst)}, ${printTerm(t.snd)})`;
    case 'With': return `<${printTerm(t.fst)}, ${printTerm(t.snd)}>`;
    case 'Bang': return `!${printTerm(t.arg, 2)}`;
    case 'App': return paren(`${printTerm(t.fn, 1)} ${printTerm(t.arg, 2)}`, 1);
    case 'Fst': return paren(`fst ${printTerm(t.arg, 2)}`, 1);
    case 'Snd': return paren(`snd ${printTerm(t.arg, 2)}`, 1);
    case 'Inl': return paren(`inl ${printTerm(t.arg, 2)} as ${printType(t.ann)}`, 0);
    case 'Inr': return paren(`inr ${printTerm(t.arg, 2)} as ${printType(t.ann)}`, 0);
    case 'Lam': return paren(`λ${t.param}:${printType(t.ann)}. ${printTerm(t.body)}`, 0);
    case 'Let': return paren(`let ${t.x} = ${printTerm(t.value)} in ${printTerm(t.body)}`, 0);
    case 'LetPair': return paren(`let (${t.x}, ${t.y}) = ${printTerm(t.value)} in ${printTerm(t.body)}`, 0);
    case 'LetUnit': return paren(`let () = ${printTerm(t.value)} in ${printTerm(t.body)}`, 0);
    case 'LetBang': return paren(`let !${t.x} = ${printTerm(t.value)} in ${printTerm(t.body)}`, 0);
    case 'Case': return paren(`case ${printTerm(t.scrut)} of inl ${t.lx} => ${printTerm(t.left)} | inr ${t.rx} => ${printTerm(t.right)}`, 0);
    case 'If': return paren(`if ${printTerm(t.cond)} then ${printTerm(t.then)} else ${printTerm(t.else)}`, 0);
  }
}

export function typeEq(a: LType, b: LType): boolean {
  if (a.tag !== b.tag) return false;
  switch (a.tag) {
    case 'Atom': return a.name === (b as typeof a).name;
    case 'Unit': case 'Bool': return true;
    case 'Bang': return typeEq(a.arg, (b as typeof a).arg);
    case 'Lolli': return typeEq(a.from, (b as typeof a).from) && typeEq(a.to, (b as typeof a).to);
    default: return typeEq(a.left, (b as typeof a).left) && typeEq(a.right, (b as typeof a).right);
  }
}

// ---------- parsing ----------

export const LIN_KEYWORDS = new Set(['let', 'in', 'axiom', 'fst', 'snd', 'inl', 'inr', 'as', 'case', 'of', 'if', 'then', 'else', 'true', 'false', 'Unit', 'Bool']);

interface Tok { kind: 'id' | 'sym' | 'eof'; text: string; line: number; col: number }

export class LinParseError extends Error {
  constructor(message: string, readonly line: number) { super(message); }
}

const SYMS = ['-o', '=>', '⊸', '⊗', '⊕', '\\', 'λ', '.', ':', '=', '(', ')', ',', '<', '>', '⟨', '⟩', '!', '*', '&', '+', '|'];

function lex(src: string): Tok[] {
  const toks: Tok[] = [];
  const lines = src.split('\n');
  for (const [i, text] of lines.entries()) {
    let j = 0;
    while (j < text.length) {
      const c = text[j];
      if (/\s/.test(c)) { j++; continue; }
      if (text.startsWith('--', j)) break;
      const m = /^[A-Za-z_][A-Za-z0-9_']*/.exec(text.slice(j));
      if (m) { toks.push({ kind: 'id', text: m[0], line: i + 1, col: j }); j += m[0].length; continue; }
      const s = SYMS.find((s) => text.startsWith(s, j));
      if (!s) throw new LinParseError(`unexpected character '${c}'`, i + 1);
      toks.push({ kind: 'sym', text: s === '⟨' ? '<' : s === '⟩' ? '>' : s, line: i + 1, col: j });
      j += s.length;
    }
  }
  toks.push({ kind: 'eof', text: '', line: lines.length, col: 0 });
  return toks;
}

class Parser {
  i = 0;
  constructor(readonly toks: Tok[]) {}
  get peek() { return this.toks[this.i]; }
  at(text: string) { return this.peek.kind !== 'eof' && this.peek.text === text; }
  next() { return this.toks[this.i++]; }
  fail(msg: string, tok = this.peek): never { throw new LinParseError(msg, tok.line); }
  expect(text: string, what = `'${text}'`) {
    if (!this.at(text)) this.fail(`expected ${what}${this.peek.kind === 'eof' ? ' at the end' : `, found '${this.peek.text}'`}`);
    return this.next();
  }
  ident(what = 'a name'): string {
    const t = this.peek;
    if (t.kind !== 'id' || LIN_KEYWORDS.has(t.text)) this.fail(`expected ${what}${t.kind === 'eof' ? ' at the end' : `, found '${t.text}'`}`);
    this.i++;
    return t.text;
  }

  // types: ⊸ (lowest, right) < ⊕ < & < ⊗ < ! and atoms
  type(): LType {
    const l = this.plus();
    if (this.at('-o') || this.at('⊸')) { this.next(); return { tag: 'Lolli', from: l, to: this.type() }; }
    return l;
  }
  plus(): LType {
    const l = this.withT();
    if (this.at('+') || this.at('⊕')) { this.next(); return { tag: 'Plus', left: l, right: this.plus() }; }
    return l;
  }
  withT(): LType {
    const l = this.tensor();
    if (this.at('&')) { this.next(); return { tag: 'With', left: l, right: this.withT() }; }
    return l;
  }
  tensor(): LType {
    const l = this.typeAtom();
    if (this.at('*') || this.at('⊗')) { this.next(); return { tag: 'Tensor', left: l, right: this.tensor() }; }
    return l;
  }
  typeAtom(): LType {
    const t = this.peek;
    if (this.at('!')) { this.next(); return { tag: 'Bang', arg: this.typeAtom() }; }
    if (this.at('(')) { this.next(); const T = this.type(); this.expect(')'); return T; }
    if (t.kind === 'id') {
      if (t.text === 'Unit') { this.next(); return { tag: 'Unit' }; }
      if (t.text === 'Bool') { this.next(); return { tag: 'Bool' }; }
      if (/^[A-Z]/.test(t.text) && !LIN_KEYWORDS.has(t.text)) { this.next(); return { tag: 'Atom', name: t.text }; }
      if (!LIN_KEYWORDS.has(t.text)) this.fail(`expected a type, found '${t.text}' (type names start with a capital letter)`);
    }
    this.fail(`expected a type${t.kind === 'eof' ? ' at the end' : `, found '${t.text}'`}`);
  }

  // terms
  term(): LTerm {
    if (this.at('\\') || this.at('λ')) {
      this.next();
      const binders: [string, LType][] = [];
      if (this.at('(')) {
        while (this.at('(')) {
          this.next();
          const x = this.ident('a variable');
          this.expect(':');
          binders.push([x, this.type()]);
          this.expect(')');
        }
      } else {
        const x = this.ident('a variable');
        if (!this.at(':')) this.fail(`λ${x} needs the type of its variable: write \\${x} : A. …`);
        this.next();
        binders.push([x, this.type()]);
      }
      this.expect('.');
      const body = this.term();
      return binders.reduceRight<LTerm>((b, [x, A]) => ({ tag: 'Lam', param: x, ann: A, body: b }), body);
    }
    if (this.at('let')) {
      this.next();
      let pat: { kind: 'pair'; x: string; y: string } | { kind: 'unit' } | { kind: 'bang'; x: string } | { kind: 'var'; x: string };
      if (this.at('(')) {
        this.next();
        if (this.at(')')) { this.next(); pat = { kind: 'unit' }; }
        else {
          const x = this.ident('a variable');
          this.expect(',');
          const y = this.ident('a variable');
          this.expect(')');
          pat = { kind: 'pair', x, y };
        }
      } else if (this.at('!')) { this.next(); pat = { kind: 'bang', x: this.ident('a variable') }; }
      else pat = { kind: 'var', x: this.ident('a variable') };
      this.expect('=');
      const value = this.term();
      this.expect('in', "'in'");
      const body = this.term();
      switch (pat.kind) {
        case 'pair': return { tag: 'LetPair', x: pat.x, y: pat.y, value, body };
        case 'unit': return { tag: 'LetUnit', value, body };
        case 'bang': return { tag: 'LetBang', x: pat.x, value, body };
        case 'var': return { tag: 'Let', x: pat.x, value, body };
      }
    }
    if (this.at('case')) {
      this.next();
      const scrut = this.term();
      this.expect('of', "'of'");
      this.expect('inl', "'inl'");
      const lx = this.ident('a variable');
      this.expect('=>');
      const left = this.term();
      this.expect('|');
      this.expect('inr', "'inr'");
      const rx = this.ident('a variable');
      this.expect('=>');
      const right = this.term();
      return { tag: 'Case', scrut, lx, left, rx, right };
    }
    if (this.at('if')) {
      this.next();
      const cond = this.term();
      this.expect('then', "'then'");
      const then = this.term();
      this.expect('else', "'else'");
      return { tag: 'If', cond, then, else: this.term() };
    }
    if (this.at('inl') || this.at('inr')) {
      const tag = this.next().text === 'inl' ? 'Inl' : 'Inr';
      const arg = this.atom();
      if (!this.at('as')) this.fail(`${tag.toLowerCase()} needs the sum type it builds: write ${tag.toLowerCase()} t as A + B`);
      this.next();
      return { tag, arg, ann: this.type() };
    }
    return this.app();
  }

  startsAtom(): boolean {
    const t = this.peek;
    if (t.kind === 'eof') return false;
    if (t.kind === 'id') return !LIN_KEYWORDS.has(t.text) || ['fst', 'snd', 'true', 'false'].includes(t.text);
    return t.text === '(' || t.text === '<' || t.text === '!';
  }

  app(): LTerm {
    if (!this.startsAtom()) this.fail(`expected a term${this.peek.kind === 'eof' ? ' at the end' : `, found '${this.peek.text}'`}`);
    let t = this.prefix();
    while (this.startsAtom()) t = { tag: 'App', fn: t, arg: this.prefix() };
    return t;
  }

  prefix(): LTerm {
    if (this.at('fst')) { this.next(); return { tag: 'Fst', arg: this.atom() }; }
    if (this.at('snd')) { this.next(); return { tag: 'Snd', arg: this.atom() }; }
    return this.atom();
  }

  atom(): LTerm {
    const t = this.peek;
    if (this.at('!')) { this.next(); return { tag: 'Bang', arg: this.atom() }; }
    if (this.at('(')) {
      this.next();
      if (this.at(')')) { this.next(); return { tag: 'Unit' }; }
      const a = this.term();
      if (this.at(',')) { this.next(); const b = this.term(); this.expect(')'); return { tag: 'Pair', fst: a, snd: b }; }
      this.expect(')');
      return a;
    }
    if (this.at('<')) {
      this.next();
      const a = this.term();
      this.expect(',');
      const b = this.term();
      this.expect('>');
      return { tag: 'With', fst: a, snd: b };
    }
    if (this.at('true')) { this.next(); return { tag: 'True' }; }
    if (this.at('false')) { this.next(); return { tag: 'False' }; }
    if (t.kind === 'id' && !LIN_KEYWORDS.has(t.text)) { this.next(); return { tag: 'Var', name: t.text }; }
    this.fail(`expected a term${t.kind === 'eof' ? ' at the end' : `, found '${t.text}'`}`);
  }

  program(): LProgram {
    const items: LItem[] = [];
    while (this.peek.kind !== 'eof') {
      const start = this.i, line = this.peek.line;
      if (items.some((it) => it.kind === 'main')) this.fail('the program\'s result must be its last line');
      if (this.at('axiom')) {
        this.next();
        const name = this.ident('the axiom\'s name');
        this.expect(':');
        items.push({ kind: 'axiom', name, type: this.type(), line });
        continue;
      }
      if (this.at('let') && this.toks[this.i + 1].kind === 'id' && !LIN_KEYWORDS.has(this.toks[this.i + 1].text)) {
        this.next();
        const name = this.ident();
        let type: LType | undefined;
        if (this.at(':')) { this.next(); type = this.type(); }
        if (this.at('=')) {
          this.next();
          const term = this.term();
          if (!this.at('in')) { items.push({ kind: 'let', name, type, term, line }); continue; }
        }
        this.i = start; // `let x = t in u`: the result
      }
      items.push({ kind: 'main', term: this.term(), line });
    }
    return { items };
  }
}

export function parseType(src: string): LType {
  const p = new Parser(lex(src));
  const T = p.type();
  if (p.peek.kind !== 'eof') p.fail(`unexpected '${p.peek.text}'`);
  return T;
}

export function parseTerm(src: string): LTerm {
  const p = new Parser(lex(src));
  const t = p.term();
  if (p.peek.kind !== 'eof') p.fail(`unexpected '${p.peek.text}'`);
  return t;
}

export function parseLinear(src: string): LProgram {
  return new Parser(lex(src)).program();
}

export function tryParseLinear(src: string): { ok: true; program: LProgram } | { ok: false; error: LinParseError } {
  try { return { ok: true, program: parseLinear(src) }; } catch (e) {
    if (e instanceof LinParseError) return { ok: false, error: e };
    throw e;
  }
}

// ---------- disciplines ----------

/** Which structural rules the checker allows on linear variables. Exchange is always allowed. */
export interface Discipline { name: string; weakening: boolean; contraction: boolean; blurb: string }

export const LINEAR: Discipline = { name: 'linear', weakening: false, contraction: false, blurb: 'exactly once' };
export const AFFINE: Discipline = { name: 'affine', weakening: true, contraction: false, blurb: 'at most once' };
export const RELEVANT: Discipline = { name: 'relevant', weakening: false, contraction: true, blurb: 'at least once' };
export const UNRESTRICTED: Discipline = { name: 'unrestricted', weakening: true, contraction: true, blurb: 'any number of times' };
export const DISCIPLINES = [LINEAR, AFFINE, RELEVANT, UNRESTRICTED];
export const disciplineByName = (n: string) => DISCIPLINES.find((d) => d.name === n);

// ---------- checking ----------

/** A variable in scope. Entries are compared by identity, so shadowing is harmless. */
export interface Entry { name: string; type: LType; lin: boolean }

export interface LDeriv {
  /** T-Var, T-App, …, Weakening, Contraction. */
  rule: string;
  /** The unrestricted variables in scope. */
  gamma: Entry[];
  /** The linear variables of the conclusion; Contraction's premise lists a variable twice. */
  delta: Entry[];
  term: LTerm;
  type: LType | null;
  premises: LDeriv[];
  error?: string;
  side?: string;
}

type Globals = ReadonlyMap<string, { type: LType | null; kind: 'axiom' | 'let' }>;

const showT = printType;
const a = (w: string) => (/^[aeiou]/.test(w) ? 'an ' : 'a ') + w;
const clipTerm = (t: LTerm) => { const s = printTerm(t); return s.length > 40 ? s.slice(0, 37) + '…' : s; };
const names = (es: Entry[]) => {
  const ns = es.map((e) => e.name);
  return ns.length === 1 ? ns[0] : ns.slice(0, -1).join(', ') + ' and ' + ns.at(-1);
};

class Checker {
  constructor(readonly disc: Discipline, readonly globals: Globals) {}

  /** The linear variables a derivation's conclusion uses, without repetition. */
  private set(d: LDeriv): Set<Entry> { return new Set(d.delta); }

  /** Order entries as they are in scope: outermost first. */
  private ordered(es: Iterable<Entry>, scope: Entry[]): Entry[] {
    const s = new Set(es);
    return scope.filter((e) => s.has(e));
  }

  private gammaOf(scope: Entry[]) { return scope.filter((e) => !e.lin); }

  /**
   * The linear variables of a premise that are visible below it: those it uses, minus the ones its
   * rule binds (`bound`).
   */
  private visible(d: LDeriv, bound: Entry[]): Entry[] {
    return [...this.set(d)].filter((e) => !bound.includes(e));
  }

  /** A premise for a binder: if the bound linear variables are unused, weakening adds them (or they're reported). */
  private binderPremise(body: LDeriv, bound: Entry[], inner: Entry[]): { premise: LDeriv; unused: Entry[] } {
    if (!body.type) return { premise: body, unused: [] };
    const used = this.set(body);
    const unused = bound.filter((e) => e.lin && !used.has(e));
    if (!unused.length || !this.disc.weakening) return { premise: body, unused };
    return { premise: this.weaken(body, unused, inner), unused: [] };
  }

  private weaken(d: LDeriv, add: Entry[], scope: Entry[]): LDeriv {
    return {
      rule: 'Weakening', gamma: d.gamma, delta: this.ordered([...d.delta, ...add], scope), term: d.term, type: d.type,
      premises: [d], side: `${names(add)} unused`,
    };
  }

  /**
   * A rule whose premises split the context (multiplicative): each linear variable goes to one
   * premise. `parts` are the linear variables each premise uses (without the ones its rule binds),
   * with how to name the premise in an error. A variable that two premises use is an error, or,
   * with contraction, a Contraction node below the rule.
   */
  private split(node: LDeriv, parts: { vars: Entry[]; label: string }[], scope: Entry[]): LDeriv {
    const count = new Map<Entry, number>();
    for (const p of parts) for (const e of new Set(p.vars)) count.set(e, (count.get(e) ?? 0) + 1);
    const all = this.ordered(count.keys(), scope);
    const twice = all.filter((e) => count.get(e)! > 1);
    node.delta = all;
    if (!twice.length || node.type === null) return node;
    if (!this.disc.contraction) {
      const where = twice.map((e) => `${e.name} is used in both ${parts.filter((p) => p.vars.includes(e)).map((p) => p.label).join(' and ')}`).join('; ');
      node.error = `${where}: ${a(this.disc.name)} variable can't be used twice (no contraction)`;
      node.type = null;
      return node;
    }
    // the rule's own conclusion lists each premise's variables: a variable used twice appears twice
    node.delta = scope.flatMap((e) => Array(count.get(e) ?? 0).fill(e) as Entry[]);
    return {
      rule: 'Contraction', gamma: node.gamma, delta: all, term: node.term, type: node.type,
      premises: [node], side: `${names(twice)} used twice`,
    };
  }

  /**
   * Branches that share the context (additive): both must use the same linear variables of the
   * outer scope. With weakening, a branch that uses fewer gets a Weakening node. Each branch comes
   * with the variable its rule binds (if any). Returns the new premises, or null with an error on `node`.
   */
  private share(node: LDeriv, branches: { d: LDeriv; bound: Entry[]; label: string }[], scope: Entry[]): LDeriv[] | null {
    const vis = branches.map((b) => new Set(this.visible(b.d, b.bound)));
    const union = this.ordered(vis.flatMap((s) => [...s]), scope);
    const missing = vis.map((s) => union.filter((e) => !s.has(e)));
    if (missing.every((m) => !m.length)) return branches.map((b) => b.d);
    if (!this.disc.weakening) {
      const [a, b] = branches, [ma, mb] = missing;
      const parts: string[] = [];
      if (ma.length) parts.push(`the ${b.label} uses ${names(ma)}, the ${a.label} doesn't`);
      if (mb.length) parts.push(`the ${a.label} uses ${names(mb)}, the ${b.label} doesn't`);
      node.error = `${parts.join(', and ')}: both must use the same ${this.disc.name} variables (no weakening)`;
      node.type = null;
      return null;
    }
    return branches.map((b, k) => missing[k].length ? this.weaken(b.d, missing[k], [...scope, ...b.bound]) : b.d);
  }

  private unusedError(node: LDeriv, unused: Entry[], where: string) {
    node.error = `${names(unused)} ${unused.length > 1 ? 'are' : 'is'} never used ${where}: ${a(this.disc.name)} variable must be used (no weakening)`;
    node.type = null;
  }

  derive(t: LTerm, scope: Entry[]): LDeriv {
    const gamma = this.gammaOf(scope);
    const node = (rule: string, type: LType | null, premises: LDeriv[], extra: Partial<LDeriv> = {}): LDeriv =>
      ({ rule, gamma, delta: [], term: t, type, premises, ...extra });
    const fail = (rule: string, premises: LDeriv[], error: string, extra: Partial<LDeriv> = {}) => node(rule, null, premises, { error, ...extra });
    const ok = (ds: LDeriv[]) => ds.every((d) => d.type);
    const lookup = (x: string) => { for (let i = scope.length - 1; i >= 0; i--) if (scope[i].name === x) return scope[i]; return null; };

    switch (t.tag) {
      case 'Var': {
        const e = lookup(t.name);
        if (e) return e.lin ? node('T-Var', e.type, [], { delta: [e] }) : node('T-UVar', e.type, [], { side: `${e.name} : ${showT(e.type)} ∈ Γ` });
        const g = this.globals.get(t.name);
        if (!g) return fail('T-Var', [], `unknown variable ${t.name}`);
        if (!g.type) return fail('T-Var', [], `${t.name} is ill typed, above`);
        return node('T-Global', g.type, [], { side: g.kind === 'axiom' ? `${t.name} is an axiom` : `${t.name} is a definition` });
      }
      case 'Unit': return node('T-Unit', { tag: 'Unit' }, []);
      case 'True': return node('T-True', { tag: 'Bool' }, []);
      case 'False': return node('T-False', { tag: 'Bool' }, []);
      case 'Lam': {
        const x: Entry = { name: t.param, type: t.ann, lin: true };
        const body = this.derive(t.body, [...scope, x]);
        const n = node('T-Abs', body.type ? { tag: 'Lolli', from: t.ann, to: body.type } : null, []);
        const { premise, unused } = this.binderPremise(body, [x], [...scope, x]);
        n.premises = [premise];
        n.delta = this.ordered(this.visible(body, [x]), scope);
        if (unused.length) this.unusedError(n, unused, `in the body of the λ`);
        return n;
      }
      case 'App': {
        const f = this.derive(t.fn, scope), a = this.derive(t.arg, scope);
        let n: LDeriv;
        if (!ok([f, a])) n = node('T-App', null, [f, a]);
        else if (f.type!.tag !== 'Lolli') n = fail('T-App', [f, a], `${clipTerm(t.fn)} is not a function: its type is ${showT(f.type!)}`);
        else if (!typeEq(f.type!.from, a.type!)) n = fail('T-App', [f, a], `the argument has type ${showT(a.type!)}, but the function expects ${showT(f.type!.from)}`);
        else n = node('T-App', f.type!.to, [f, a]);
        return this.split(n, [this.part(f, [], t.fn), this.part(a, [], t.arg)], scope);
      }
      case 'Pair': {
        const a = this.derive(t.fst, scope), b = this.derive(t.snd, scope);
        const n = node('T-Pair', ok([a, b]) ? { tag: 'Tensor', left: a.type!, right: b.type! } : null, [a, b]);
        return this.split(n, [this.part(a, [], t.fst), this.part(b, [], t.snd)], scope);
      }
      case 'LetPair': case 'Let': {
        const rule = t.tag === 'Let' ? 'T-Let' : 'T-LetPair';
        const v = this.derive(t.value, scope);
        if (!v.type) return node(rule, null, [v], { delta: v.delta });
        let bound: Entry[];
        if (t.tag === 'Let') bound = [{ name: t.x, type: v.type, lin: true }];
        else {
          if (v.type.tag !== 'Tensor') return fail(rule, [v], `let (${t.x}, ${t.y}) = … takes apart a pair A ⊗ B, but ${clipTerm(t.value)} has type ${showT(v.type)}${v.type.tag === 'With' ? ': use fst or snd to pick one side of a choice A & B' : ''}`, { delta: v.delta });
          if (t.x === t.y) return fail(rule, [v], 'the two variables must be different', { delta: v.delta });
          bound = [{ name: t.x, type: v.type.left, lin: true }, { name: t.y, type: v.type.right, lin: true }];
        }
        const inner = [...scope, ...bound];
        const body = this.derive(t.body, inner);
        const n = node(rule, body.type, []);
        const { premise, unused } = this.binderPremise(body, bound, inner);
        n.premises = [v, premise];
        if (unused.length) this.unusedError(n, unused, 'after the let');
        return this.split(n, [this.part(v, [], t.value), this.part(body, bound, t.body)], scope);
      }
      case 'LetUnit': {
        const v = this.derive(t.value, scope), body = this.derive(t.body, scope);
        let n: LDeriv;
        if (!ok([v, body])) n = node('T-LetUnit', null, [v, body]);
        else if (v.type!.tag !== 'Unit') n = fail('T-LetUnit', [v, body], `let () = … expects a Unit, but ${clipTerm(t.value)} has type ${showT(v.type!)}`);
        else n = node('T-LetUnit', body.type, [v, body]);
        return this.split(n, [this.part(v, [], t.value), this.part(body, [], t.body)], scope);
      }
      case 'With': {
        const a = this.derive(t.fst, scope), b = this.derive(t.snd, scope);
        const n = node('T-With', ok([a, b]) ? { tag: 'With', left: a.type!, right: b.type! } : null, [a, b]);
        n.delta = this.ordered([...a.delta, ...b.delta], scope);
        if (!n.type) return n;
        const ps = this.share(n, [{ d: a, bound: [], label: 'first component' }, { d: b, bound: [], label: 'second component' }], scope);
        if (ps) n.premises = ps;
        return n;
      }
      case 'Fst': case 'Snd': {
        const rule = t.tag === 'Fst' ? 'T-Fst' : 'T-Snd';
        const p = this.derive(t.arg, scope);
        if (!p.type) return node(rule, null, [p], { delta: p.delta });
        if (p.type.tag !== 'With') return fail(rule, [p], `${t.tag === 'Fst' ? 'fst' : 'snd'} expects a choice A & B, but ${clipTerm(t.arg)} has type ${showT(p.type)}${p.type.tag === 'Tensor' ? ': take apart a pair A ⊗ B with let (x, y) = …' : ''}`, { delta: p.delta });
        return node(rule, t.tag === 'Fst' ? p.type.left : p.type.right, [p], { delta: p.delta });
      }
      case 'Inl': case 'Inr': {
        const rule = t.tag === 'Inl' ? 'T-Inl' : 'T-Inr';
        const a = this.derive(t.arg, scope);
        if (!a.type) return node(rule, null, [a], { delta: a.delta });
        if (t.ann.tag !== 'Plus') return fail(rule, [a], `${t.tag.toLowerCase()} builds a sum A ⊕ B, not ${showT(t.ann)}`, { delta: a.delta });
        const want = t.tag === 'Inl' ? t.ann.left : t.ann.right;
        if (!typeEq(want, a.type)) return fail(rule, [a], `${clipTerm(t.arg)} has type ${showT(a.type)}, but the ${t.tag === 'Inl' ? 'left' : 'right'} side of ${showT(t.ann)} is ${showT(want)}`, { delta: a.delta });
        return node(rule, t.ann, [a], { delta: a.delta });
      }
      case 'Case': {
        const s = this.derive(t.scrut, scope);
        if (!s.type) return node('T-Case', null, [s], { delta: s.delta });
        if (s.type.tag !== 'Plus') return fail('T-Case', [s], `case expects a sum A ⊕ B, but ${clipTerm(t.scrut)} has type ${showT(s.type)}`, { delta: s.delta });
        const x: Entry = { name: t.lx, type: s.type.left, lin: true }, y: Entry = { name: t.rx, type: s.type.right, lin: true };
        const l = this.derive(t.left, [...scope, x]), r = this.derive(t.right, [...scope, y]);
        const n = node('T-Case', null, [s, l, r]);
        const branches = () => this.ordered([...this.visible(n.premises[1], [x]), ...this.visible(n.premises[2], [y])], scope);
        const done = () => this.split(n, [this.part(s, [], t.scrut), { vars: branches(), label: 'the branches' }], scope);
        if (!ok([l, r])) return done();
        if (!typeEq(l.type!, r.type!)) { n.error = `the branches have different types: ${showT(l.type!)} and ${showT(r.type!)}`; return done(); }
        // each branch must use its own variable; then the branches share the rest of the context
        const lp = this.binderPremise(l, [x], [...scope, x]), rp = this.binderPremise(r, [y], [...scope, y]);
        n.premises = [s, lp.premise, rp.premise];
        if (lp.unused.length) { this.unusedError(n, lp.unused, 'in the inl branch'); return done(); }
        if (rp.unused.length) { this.unusedError(n, rp.unused, 'in the inr branch'); return done(); }
        n.type = l.type;
        const shared = this.share(n, [{ d: lp.premise, bound: [x], label: 'inl branch' }, { d: rp.premise, bound: [y], label: 'inr branch' }], scope);
        if (shared) n.premises = [s, ...shared];
        return done();
      }
      case 'If': {
        const c = this.derive(t.cond, scope), a = this.derive(t.then, scope), b = this.derive(t.else, scope);
        const n = node('T-If', null, [c, a, b]);
        const done = () => this.split(n, [this.part(c, [], t.cond), { vars: this.ordered([...n.premises[1].delta, ...n.premises[2].delta], scope), label: 'the branches' }], scope);
        if (!ok([c, a, b])) return done();
        if (c.type!.tag !== 'Bool') n.error = `the condition has type ${showT(c.type!)}, not Bool`;
        else if (!typeEq(a.type!, b.type!)) n.error = `the branches have different types: ${showT(a.type!)} and ${showT(b.type!)}`;
        else {
          n.type = a.type;
          const shared = this.share(n, [{ d: a, bound: [], label: 'then branch' }, { d: b, bound: [], label: 'else branch' }], scope);
          if (shared) n.premises = [c, ...shared];
        }
        return done();
      }
      case 'Bang': {
        const a = this.derive(t.arg, scope);
        if (!a.type) return node('T-Bang', null, [a], { delta: a.delta });
        if (a.delta.length && !(this.disc.weakening && this.disc.contraction))
          return fail('T-Bang', [a], `!${clipTerm(t.arg)} can be copied, so it may only use unrestricted variables, and ${names(a.delta)} ${a.delta.length > 1 ? 'are' : 'is'} ${this.disc.name}`, { delta: a.delta });
        return node('T-Bang', { tag: 'Bang', arg: a.type }, [a], { delta: a.delta });
      }
      case 'LetBang': {
        const v = this.derive(t.value, scope);
        if (!v.type) return node('T-LetBang', null, [v], { delta: v.delta });
        if (v.type.tag !== 'Bang') return fail('T-LetBang', [v], `let !${t.x} = … expects a !A, but ${clipTerm(t.value)} has type ${showT(v.type)}`, { delta: v.delta });
        const x: Entry = { name: t.x, type: v.type.arg, lin: false };
        const body = this.derive(t.body, [...scope, x]);
        const n = node('T-LetBang', body.type, [v, body]);
        return this.split(n, [this.part(v, [], t.value), this.part(body, [], t.body)], scope);
      }
    }
  }

  /** A premise of a multiplicative rule: the linear variables it uses, minus those the rule binds. */
  private part(d: LDeriv, bound: Entry[], t: LTerm) { return { vars: this.visible(d, bound), label: `\`${clipTerm(t)}\`` }; }
}

/** The derivation of Γ ; Δ ⊢ t : A, for a closed term (Γ and Δ empty) under the given globals. */
export function deriveLinear(t: LTerm, disc: Discipline = LINEAR, globals: Globals = new Map()): LDeriv {
  return new Checker(disc, globals).derive(t, []);
}

export function firstError(d: LDeriv): LDeriv | null {
  for (const p of d.premises) { const e = firstError(p); if (e) return e; }
  return d.error ? d : null;
}

export interface LItemResult {
  item: LItem;
  type: LType | null;
  derivation?: LDeriv;
  error?: string;
}

export function checkLinear(prog: LProgram, disc: Discipline = LINEAR): LItemResult[] {
  const globals = new Map<string, { type: LType | null; kind: 'axiom' | 'let' }>();
  const out: LItemResult[] = [];
  for (const item of prog.items) {
    if (item.kind === 'axiom') {
      globals.set(item.name!, { type: item.type!, kind: 'axiom' });
      out.push({ item, type: item.type! });
      continue;
    }
    const d = new Checker(disc, globals).derive(item.term!, []);
    let type = d.type, error = firstError(d)?.error;
    if (type && item.type && !typeEq(type, item.type)) {
      error = `its type is ${printType(type)}, not ${printType(item.type)} as declared`;
      type = null;
    }
    if (!type && !error) error = 'type error';
    if (item.name) globals.set(item.name, { type, kind: 'let' });
    out.push({ item, type, derivation: d, ...(error ? { error } : {}) });
  }
  return out;
}

export function checkLinearSource(src: string, disc: Discipline = LINEAR) {
  return checkLinear(parseLinear(src), disc);
}

/** Γ ; Δ, as the derivation shows it. */
export function printContext(gamma: Entry[], delta: Entry[]): string {
  const p = (es: Entry[]) => es.map((e) => `${e.name} : ${printType(e.type)}`).join(', ');
  if (!gamma.length) return p(delta);
  return `${p(gamma)} ; ${delta.length ? p(delta) : '·'}`;
}

/** Every rule used in a derivation, from the bottom, in order (for tests and the text). */
export function rulesOf(d: LDeriv, out: string[] = []): string[] {
  out.push(d.rule);
  d.premises.forEach((p) => rulesOf(p, out));
  return out;
}
