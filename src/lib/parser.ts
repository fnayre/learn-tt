// Lexer and recursive-descent parser for the course's languages.
//
// A program is a sequence of items. An item starts on a line that is not indented;
// indented lines continue the previous item. Items are definitions `let name = term`
// and, last, at most one expression: the program's result.
//
//   -- comments run to the end of the line
//   let twice = \f:Nat->Nat. \x:Nat. f (f x)
//   twice (\n:Nat. succ n) 0
//
// The `data` level of chapter 4 adds:
//   unit   (t, u)   fst t   snd t   {x = t, y = u}   t.x
//   inl t as T   inr t as T   case t of inl x => u | inr y => w
//   let x = t in u   fix t
// and the types  Unit   T * U   T + U   {x: T, y: U}.
//
// The `logic` level of chapter 6 keeps pairs, sums, unit and let, drops booleans,
// numbers, records and fix, and adds `absurd t as T`, the type Empty, and type
// variables (atomic propositions) A, B, …. Types can be written as propositions:
//   A /\ B  or  A ∧ B  for  A * B,   A \/ B  or  A ∨ B  for  A + B,
//   ~A  or  ¬A  for  A -> Empty,   False / ⊥  for Empty,   True / ⊤  for Unit.
//
// The `systemf` level of chapter 9 is the data level without records and fix, plus
//   /\X. t  or  ΛX. t      type abstraction
//   t [T]                  type application
//   forall X. T  or  ∀X. T  polymorphic types; type variables are capitalized names X, A, …
//   type CNat = forall X. (X -> X) -> X -> X     an abbreviation for a closed type
// Chapter 11 adds records, as at the data level, and existential types:
//   exists X. T  or  ∃X. T     existential types
//   {*T, t} as exists X. U      a package: the witness type T, and t : [X := T] U
//   let {X, x} = t in u         open a package: X is an abstract type, x : U
//
// The `fomega` level of chapter 12 is the systemf level, plus type operators and kinds:
//   \A. T  or  λA. T          a type operator (in a type), A :: *
//   \F :: * -> *. T            a parameter of another kind; also (F :: * => *) in a list of binders
//   F T                        the application of a type operator
//   forall F :: * -> *. T,  /\F :: * -> *. t,  exists F :: * -> *. T     kinds on the other binders
//   type Pair A B = T          a type definition with parameters: Pair = λA B. T
// Kinds are * and K -> K (or K => K, K ⇒ K). Type definitions stay names in the program.
//
// The `sub` level of chapter 13 is the stlc level with unit, records, let and fix, plus:
//   Top                       the supertype of every type
//   t as T                    ascription: t, seen as having type T
//   ref t   !t   t := u       references: allocate, read, write; the type Ref T
//   /\X <: T. t   t [T]       bounded quantification, of type  forall X <: T. U  (no bound: <: Top)
//   type Point = {x: Nat}     an abbreviation for a closed type, as at the systemf level
//
// The `rec` level of chapter 14 is the data level, plus recursive types:
//   mu X. T  or  μX. T        a recursive type; X stands for the whole type inside T
//   fold t as T                turn a [X := μX. U] U into a μX. U (T must be one, or name one)
//   unfold t                   the other way
//   type NatList = mu L. Unit + Nat * L     an abbreviation for a closed type
//
// The `bidi` level of chapter 15 is the data level, where the checker can find the missing
// annotations in the context:
//   \x. t                       a λ without annotation, checked against a known function type
//   inl t   inr t               injections without `as`, checked against a known sum type
//   (t : T)                     ascription: check t against T
//   let f : T = t               a definition with a signature
//   ?                           the unknown type of gradual typing
//   type Point = {x: Nat}       an abbreviation for a closed type
//
// The `ml` level of chapter 8 is the data level without records, where annotations are
// optional: `\x. t`, and `inl t`, `inr t` without `as`. Annotations may name type
// variables 'a, 'b, …, which stand for unknown types to infer.

import { type Kind, type Level, type Term, type Type, STAR, karrow, ftvType, Bool, Empty, Nat, Unit, tvar, arrow, app, churchNumeral, freeVars, lam, nat, prod, sum, v } from './syntax';

export class ParseError extends Error {
  constructor(message: string, readonly line: number, readonly col: number) { super(message); }
}

type TokKind = 'ident' | 'num' | 'kw' | 'sym' | 'eof';
interface Token { kind: TokKind; text: string; line: number; col: number }

const CONSTANT_KEYWORDS = ['if', 'then', 'else', 'true', 'false', 'succ', 'pred', 'iszero'];
const KEYWORDS: Record<Level, Set<string>> = {
  arith: new Set(CONSTANT_KEYWORDS),
  untyped: new Set(['let']),
  stlc: new Set(['let', ...CONSTANT_KEYWORDS]),
  data: new Set(['let', ...CONSTANT_KEYWORDS, 'unit', 'fst', 'snd', 'inl', 'inr', 'as', 'case', 'of', 'in', 'fix']),
  logic: new Set(['let', 'unit', 'fst', 'snd', 'inl', 'inr', 'as', 'case', 'of', 'in', 'absurd']),
  control: new Set(['let', ...CONSTANT_KEYWORDS, 'unit', 'fst', 'snd', 'inl', 'inr', 'as', 'case', 'of', 'in', 'fix', 'absurd', 'callcc']),
  ml: new Set(['let', ...CONSTANT_KEYWORDS, 'unit', 'fst', 'snd', 'inl', 'inr', 'as', 'case', 'of', 'in', 'fix']),
  systemf: new Set(['let', ...CONSTANT_KEYWORDS, 'unit', 'fst', 'snd', 'inl', 'inr', 'as', 'case', 'of', 'in', 'forall', 'exists', 'type', 'eq']),
  fomega: new Set(['let', ...CONSTANT_KEYWORDS, 'unit', 'fst', 'snd', 'inl', 'inr', 'as', 'case', 'of', 'in', 'forall', 'exists', 'type', 'eq']),
  sub: new Set(['let', ...CONSTANT_KEYWORDS, 'unit', 'in', 'fix', 'ref', 'as', 'forall', 'type']),
  rec: new Set(['let', ...CONSTANT_KEYWORDS, 'unit', 'fst', 'snd', 'inl', 'inr', 'as', 'case', 'of', 'in', 'fix', 'fold', 'unfold', 'mu', 'type']),
  bidi: new Set(['let', ...CONSTANT_KEYWORDS, 'unit', 'fst', 'snd', 'inl', 'inr', 'as', 'case', 'of', 'in', 'fix', 'type']),
};

/** System F and Fω. */
const isF = (level: Level) => level === 'systemf' || level === 'fomega';
/** Levels with type abstraction Λ and type application t [T]. */
const hasTAbs = (level: Level) => isF(level) || level === 'sub';

/** The keywords of a level (for syntax highlighting). */
export const keywordsOf = (level: Level): ReadonlySet<string> => KEYWORDS[level];

function tokenize(src: string, level: Level): Token[] {
  const toks: Token[] = [];
  const lines = src.split('\n');
  for (let ln = 0; ln < lines.length; ln++) {
    const s = lines[ln];
    let i = 0;
    while (i < s.length) {
      const c = s[i];
      if (c === ' ' || c === '\t' || c === '\r') { i++; continue; }
      if (s.startsWith('--', i)) break;
      const tok = (kind: TokKind, text: string) => { toks.push({ kind, text, line: ln + 1, col: i }); i += text.length; };
      const tv = level === 'ml' ? /^'[a-z][A-Za-z0-9_]*/.exec(s.slice(i)) : null;
      if (tv) { tok('ident', tv[0]); continue; }
      const id = /^[A-Za-z_][A-Za-z0-9_']*[₀-₉]*/.exec(s.slice(i));
      if (id) { tok(KEYWORDS[level].has(id[0]) ? 'kw' : 'ident', id[0]); continue; }
      const num = /^[0-9]+/.exec(s.slice(i));
      if (num) { tok('num', num[0]); continue; }
      if (s.startsWith('->', i)) { tok('sym', '->'); continue; }
      if (level === 'sub') {
        if (s.startsWith('<:', i)) { tok('sym', '<:'); continue; }
        if (c === '≤') { toks.push({ kind: 'sym', text: '<:', line: ln + 1, col: i }); i++; continue; }
        if (s.startsWith(':=', i)) { tok('sym', ':='); continue; }
        if (c === '!') { tok('sym', '!'); continue; }
      }
      if (level === 'rec' && c === 'μ') { toks.push({ kind: 'kw', text: 'mu', line: ln + 1, col: i }); i++; continue; }
      if (level === 'fomega' && s.startsWith('::', i)) { tok('sym', '::'); continue; }
      if (hasTAbs(level) && (s.startsWith('/\\', i) || c === 'Λ')) { toks.push({ kind: 'sym', text: 'Λ', line: ln + 1, col: i }); i += c === 'Λ' ? 1 : 2; continue; }
      if (hasTAbs(level) && c === '∀') { toks.push({ kind: 'kw', text: 'forall', line: ln + 1, col: i }); i++; continue; }
      if (isF(level) && c === '∃') { toks.push({ kind: 'kw', text: 'exists', line: ln + 1, col: i }); i++; continue; }
      if (s.startsWith('/\\', i)) { toks.push({ kind: 'sym', text: '*', line: ln + 1, col: i }); i += 2; continue; }
      if (s.startsWith('\\/', i)) { toks.push({ kind: 'sym', text: '+', line: ln + 1, col: i }); i += 2; continue; }
      if (c === '⊥' || c === '⊤') { toks.push({ kind: 'ident', text: c === '⊥' ? 'Empty' : 'Unit', line: ln + 1, col: i }); i++; continue; }
      if (s.startsWith('=>', i)) { tok('sym', '=>'); continue; }
      const SYMS: Record<string, string> = { 'λ': '\\', '→': '->', '⇒': '=>', '×': '*', '∧': '*', '∨': '+', '¬': '~' };
      if (SYMS[c]) { toks.push({ kind: 'sym', text: SYMS[c], line: ln + 1, col: i }); i++; continue; }
      if (level === 'bidi' && c === '?') { tok('sym', '?'); continue; }
      if ('\\.():=,{}*+|~[]'.includes(c)) { tok('sym', c); continue; }
      throw new ParseError(`unexpected character '${c}'`, ln + 1, i);
    }
  }
  return toks;
}

class Parser {
  i = 0;
  /** Type variables bound by the enclosing ∀s and Λs: they hide type abbreviations of the same name. */
  private tbound: string[] = [];
  constructor(private toks: Token[], private level: Level, private end: Token, private aliases: ReadonlyMap<string, Type> = new Map()) {}

  peek(): Token { return this.toks[this.i] ?? this.end; }
  next(): Token { return this.toks[this.i++] ?? this.end; }
  isNext(text: string): boolean { return this.is(text); }
  withBound<T>(names: string[], f: () => T): T {
    this.tbound.push(...names);
    try { return f(); } finally { this.tbound.length -= names.length; }
  }
  private is(text: string): boolean { const t = this.peek(); return (t.kind === 'sym' || t.kind === 'kw') && t.text === text; }
  fail(msg: string, t = this.peek()): never { throw new ParseError(msg, t.line, t.col); }
  expect(text: string, what = `'${text}'`): Token {
    if (!this.is(text)) this.fail(`expected ${what}, found ${describe(this.peek())}`);
    return this.next();
  }
  atEnd() { return this.peek().kind === 'eof'; }

  ident(what = 'a name'): string {
    const t = this.peek();
    if (t.kind !== 'ident') this.fail(`expected ${what}, found ${describe(t)}`);
    this.next();
    return t.text;
  }

  /** Pairs, sums, unit and let. */
  private get data() { return this.level === 'data' || this.level === 'rec' || this.level === 'bidi' || this.level === 'logic' || this.level === 'control' || this.level === 'ml' || isF(this.level); }
  /** Records (fix is in the unary keywords of each level). */
  private get records() { return this.level === 'data' || this.level === 'rec' || this.level === 'bidi' || this.level === 'control' || isF(this.level) || this.level === 'sub'; }
  /** Chapter 13: let, unit and fix without pairs and sums; ascription, references and bounded ∀. */
  private get sub() { return this.level === 'sub'; }
  /** Chapter 14: μ-types, fold and unfold. */
  private get rec() { return this.level === 'rec'; }
  /** Chapter 15: optional annotations, (t : T), and the unknown type ?. */
  get bidi() { return this.level === 'bidi'; }
  /** Propositions: type variables, ~, Empty and absurd. */
  private get logic() { return this.level === 'logic' || this.level === 'control'; }

  // type := sumtype ('->' type)?    sumtype := prodtype ('+' sumtype)?    prodtype := atype ('*' prodtype)?
  type(): Type {
    if (this.level === 'fomega' && (this.is('forall') || this.is('exists') || this.is('\\'))) {
      const tag = this.is('\\') ? 'TyLam' : this.is('forall') ? 'Forall' : 'Exists';
      this.next();
      const bs = this.binders();
      this.expect('.', `'.' after the ${tag === 'TyLam' ? 'parameters' : 'type variables'}`);
      this.tbound.push(...bs.map((b) => b.name));
      const body = this.type();
      this.tbound.length -= bs.length;
      return bs.reduceRight<Type>((body, { name, kind }) => tag === 'TyLam' ? { tag, name, kind, body }
        : kind.tag === 'Star' ? { tag, name, body } : { tag, name, kind, body }, body);
    }
    if (this.sub && this.is('forall')) {
      this.next();
      const { names, bound } = this.boundedBinders();
      this.expect('.', "'.' after the type variables");
      this.tbound.push(...names);
      const body = this.type();
      this.tbound.length -= names.length;
      return names.reduceRight<Type>((b, name) => bound ? { tag: 'Forall', name, bound, body: b } : { tag: 'Forall', name, body: b }, body);
    }
    if (this.rec && this.is('mu')) {
      this.next();
      const name = this.typeVarName();
      this.expect('.', `'.' after ${name}`);
      const body = this.withBound([name], () => this.type());
      return { tag: 'Mu', name, body };
    }
    if (this.level === 'systemf' && (this.is('forall') || this.is('exists'))) {
      const tag = this.next().text === 'forall' ? 'Forall' : 'Exists';
      const names = [this.typeVarName()];
      while (this.peek().kind === 'ident') names.push(this.typeVarName());
      this.expect('.', "'.' after the type variables");
      this.tbound.push(...names);
      const body = this.type();
      this.tbound.length -= names.length;
      return names.reduceRight<Type>((b, name) => ({ tag, name, body: b }), body);
    }
    const left = this.sumType();
    if (this.is('->')) { this.next(); return arrow(left, this.type()); }
    return left;
  }
  private sumType(): Type {
    const left = this.prodType();
    if (this.data && this.is('+')) { this.next(); return sum(left, this.sumType()); }
    return left;
  }
  private prodType(): Type {
    const left = this.level === 'fomega' ? this.appType() : this.atype();
    if (this.data && this.is('*')) { this.next(); return prod(left, this.prodType()); }
    return left;
  }
  /** Fω: a type operator applied to arguments, F A B. */
  private appType(): Type {
    let T = this.atype();
    while (this.startsTypeAtom()) T = { tag: 'TyApp', fn: T, arg: this.atype() };
    return T;
  }
  private startsTypeAtom(): boolean {
    const t = this.peek();
    if (t.kind === 'ident') return /^[A-Z]/.test(t.text);
    return this.is('(') || (this.is('{') && this.toks[this.i + 1]?.text !== '*');
  }

  /** Chapter 13: the binders of ∀ and Λ: X Y (each <: Top), or one variable with a bound, X <: T. */
  boundedBinders(): { names: string[]; bound?: Type } {
    const names = [this.typeVarName()];
    if (this.is('<:')) { this.next(); return { names, bound: this.type() }; }
    while (this.peek().kind === 'ident') names.push(this.typeVarName());
    if (this.is('<:')) this.fail('only one type variable can have a bound: write forall X <: T. forall Y <: U. …');
    return { names };
  }

  /** Fω: kind := * | kind -> kind | (kind). Also written =>, ⇒. */
  kind(): Kind {
    let from: Kind;
    if (this.is('*')) { this.next(); from = STAR; }
    else if (this.is('(')) { this.next(); from = this.kind(); this.expect(')'); }
    else return this.fail(`expected a kind (*, * -> *, …), found ${describe(this.peek())}`);
    if (this.is('->') || this.is('=>')) { this.next(); return karrow(from, this.kind()); }
    return from;
  }

  /**
   * Fω: the binders of λ, ∀, ∃ and Λ: X Y, X Y :: K (the kind is for all of them),
   * or groups (F :: K) X. A variable without a kind has kind *.
   */
  binders(): { name: string; kind: Kind }[] {
    const out: { name: string; kind: Kind }[] = [];
    let bare: { name: string; kind: Kind }[] = [];
    for (;;) {
      if (this.is('(')) {
        this.next();
        const names = [this.typeVarName()];
        while (this.peek().kind === 'ident') names.push(this.typeVarName());
        this.expect('::', "'::' and a kind");
        const kind = this.kind();
        this.expect(')');
        out.push(...names.map((name) => ({ name, kind })));
      } else if (this.peek().kind === 'ident') {
        const b = { name: this.typeVarName(), kind: STAR };
        out.push(b); bare.push(b);
      } else break;
      if (this.is('::')) {
        this.next();
        const kind = this.kind();
        for (const b of bare) b.kind = kind;
        bare = [];
      }
    }
    if (!out.length) this.fail(`expected a type variable, found ${describe(this.peek())}`);
    return out;
  }

  private atype(): Type {
    const t = this.peek();
    if (this.is('(')) { this.next(); const ty = this.type(); this.expect(')'); return ty; }
    if (t.kind === 'ident' && t.text === 'Bool') { this.next(); return Bool; }
    if (t.kind === 'ident' && t.text === 'Nat') { this.next(); return Nat; }
    if ((this.data || this.sub) && t.kind === 'ident' && t.text === 'Unit') { this.next(); return Unit; }
    if (this.level === 'ml' && t.kind === 'ident' && t.text.startsWith("'")) { this.next(); return tvar(t.text); }
    if (this.level === 'fomega' && t.kind === 'ident' && /^[A-Z]/.test(t.text) && !['Bool', 'Nat', 'Unit'].includes(t.text)) {
      this.next();
      return this.aliases.has(t.text) && !this.tbound.includes(t.text) ? { tag: 'Alias', name: t.text } : tvar(t.text);
    }
    if (this.level === 'fomega' && (this.is('forall') || this.is('exists') || this.is('\\'))) return this.type();
    if (this.sub && t.kind === 'ident' && t.text === 'Top') { this.next(); return { tag: 'Top' }; }
    if (this.sub && t.kind === 'ident' && t.text === 'Ref') {
      this.next();
      if (!this.startsTypeArg()) this.fail(`'Ref' needs the type of what the cell holds, e.g. Ref Nat`);
      return { tag: 'Ref', arg: this.atype() };
    }
    if (this.sub && this.is('forall')) return this.type();
    if (this.rec && this.is('mu')) return this.type();
    if (this.bidi && this.is('?')) { this.next(); return { tag: 'Dyn' }; }
    if (this.bidi && t.kind === 'ident' && this.aliases.has(t.text)) { this.next(); return this.aliases.get(t.text)!; }
    if ((this.level === 'systemf' || this.sub || this.rec) && t.kind === 'ident' && /^[A-Z]/.test(t.text) && !['Bool', 'Nat', 'Unit'].includes(t.text)) {
      this.next();
      const alias = this.aliases.get(t.text);
      return alias && !this.tbound.includes(t.text) ? alias : tvar(t.text);
    }
    if (this.level === 'systemf' && (this.is('forall') || this.is('exists'))) return this.type();
    if (this.logic) {
      if (this.is('~')) { this.next(); return arrow(this.atype(), Empty); }
      if (t.kind === 'ident' && (t.text === 'Empty' || t.text === 'False')) { this.next(); return Empty; }
      if (t.kind === 'ident' && t.text === 'True') { this.next(); return Unit; }
      if (t.kind === 'ident' && /^[A-Z]/.test(t.text)) { this.next(); return tvar(t.text); }
      if (t.kind === 'ident') this.fail(`propositions are written with capital letters, like A or P ('${t.text}')`);
    }
    if (this.records && this.is('{')) {
      this.next();
      const fields: { label: string; type: Type }[] = [];
      while (!this.is('}')) {
        const lt = this.peek();
        const label = this.ident('a field name');
        if (fields.some((f) => f.label === label)) this.fail(`the field '${label}' appears twice`, lt);
        this.expect(':', "':' and a type");
        fields.push({ label, type: this.type() });
        if (!this.is('}')) this.expect(',', "',' or '}'");
      }
      this.next();
      return { tag: 'Record', fields };
    }
    const all = this.bidi ? 'Bool, Nat, Unit, T -> U, T * U, T + U, records {x: T, …}, the unknown type ? and the abbreviations defined with type'
      : this.rec ? 'Bool, Nat, Unit, T -> U, T * U, T + U, records {x: T, …}, type variables X, Y, … and mu X. T'
      : this.sub ? 'Bool, Nat, Unit, Top, T -> U, records {x: T, …}, Ref T, type variables X, Y, … and forall X <: T. U'
      : this.level === 'fomega' ? 'Bool, Nat, Unit, T -> U, T * U, T + U, records {x: T, …}, type variables X, Y, …, forall X. T, exists X. T, type operators \\X. T and their applications F T'
      : this.level === 'systemf' ? 'Bool, Nat, Unit, T -> U, T * U, T + U, records {x: T, …}, type variables X, Y, …, forall X. T and exists X. T'
      : this.records ? 'Bool, Nat, Unit, T -> U, T * U, T + U and records {x: T, …}'
      : this.level === 'ml' ? "Bool, Nat, Unit, T -> U, T * U, T + U and type variables 'a, 'b, …"
      : 'Bool, Nat and T -> U';
    if (t.kind === 'ident') this.fail(`unknown type '${t.text}' (the types are ${all})`);
    return this.fail(`expected a type, found ${describe(t)}`);
  }

  // term := λ binders . term | if term then term else term | application
  /** Chapter 13: can an argument of Ref start here? */
  private startsTypeArg(): boolean {
    const t = this.peek();
    return t.kind === 'ident' || this.is('(') || this.is('{');
  }

  /** A type variable's name: capitalized. */
  typeVarName(): string {
    const t = this.peek();
    const x = this.ident('a type variable');
    if (!/^[A-Z]/.test(x) || ['Bool', 'Nat', 'Unit', 'Top', 'Ref'].includes(x)) this.fail(`type variables are capitalized names like X or A ('${x}')`, t);
    return x;
  }

  term(): Term {
    if (this.is('\\')) return this.lambda();
    if (this.is('Λ')) return this.typeLambda();
    if (this.is('if')) return this.ifThenElse();
    if (isF(this.level) && this.is('{') && this.toks[this.i + 1]?.text === '*') return this.pack();
    if (this.data) {
      if (this.is('let')) return this.letIn();
      if (this.is('case')) return this.caseOf();
      if (this.is('inl') || this.is('inr') || this.is('absurd') || (this.rec && this.is('fold'))) return this.injection();
    }
    if (this.sub) {
      if (this.is('let')) return this.letIn();
      return this.subTail(this.application());
    }
    return this.application();
  }

  /** Chapter 13: t as T (repeatable), then t := u. Both extend as far right as possible. */
  private subTail(t: Term): Term {
    while (this.is('as')) { this.next(); t = { tag: 'Ascribe', arg: t, ann: this.type() }; }
    if (this.is(':=')) { this.next(); return { tag: 'Assign', target: t, value: this.term() }; }
    return t;
  }

  /** Terms that extend as far to the right as possible; allowed as the last argument of an application. */
  private startsOpenTerm(): boolean {
    if (isF(this.level) && this.is('{') && this.toks[this.i + 1]?.text === '*') return true;
    return this.is('\\') || this.is('Λ') || this.is('if') || (this.rec && this.is('fold')) || (this.data && ['let', 'case', 'inl', 'inr', 'absurd'].some((k) => this.is(k))) || (this.sub && this.is('let'));
  }

  /** {*T, t} as ∃X. U */
  private pack(): Term {
    this.next(); this.next();
    const witness = this.type();
    this.expect(',', "',' after the witness type");
    const arg = this.term();
    this.expect('}', "'}'");
    this.expect('as', "'as' and the existential type ({*T, t} as exists X. U)");
    return { tag: 'Pack', witness, arg, ann: this.type() };
  }

  private letIn(): Term {
    this.next();
    if (isF(this.level) && this.is('{')) {
      // let {X, x} = t in u
      this.next();
      const tyName = this.typeVarName();
      this.expect(',', "',' and a variable name");
      const name = this.ident('a variable name');
      this.expect('}', "'}'");
      this.expect('=', "'='");
      const value = this.term();
      this.expect('in', "'in'");
      this.tbound.push(tyName);
      const body = this.term();
      this.tbound.length--;
      return { tag: 'Unpack', tyName, name, value, body };
    }
    const name = this.ident('a name');
    this.expect('=', "'='");
    const value = this.term();
    this.expect('in', "'in'");
    return { tag: 'Let', name, value, body: this.term() };
  }

  private caseOf(): Term {
    this.next();
    const scrut = this.term();
    this.expect('of', "'of'");
    this.expect('inl', "'inl'");
    const lx = this.ident('a variable name');
    this.expect('=>', "'=>'");
    const left = this.term();
    this.expect('|', "'|'");
    this.expect('inr', "'inr'");
    const rx = this.ident('a variable name');
    this.expect('=>', "'=>'");
    const right = this.term();
    return { tag: 'Case', scrut, lx, left, rx, right };
  }

  private injection(): Term {
    const kw = this.next();
    if (!this.startsAtom()) this.fail(`'${kw.text}' needs an argument`);
    const arg = this.application();
    if (kw.text === 'fold') {
      this.expect('as', "'as' and the recursive type (fold t as T)");
      return { tag: 'Fold', arg, ann: this.type() };
    }
    if (kw.text === 'absurd') {
      this.expect('as', "'as' and the type of the result (absurd t as T)");
      return { tag: 'Absurd', arg, ann: this.type() };
    }
    if ((this.level === 'ml' || this.bidi) && !this.is('as')) return { tag: kw.text === 'inl' ? 'Inl' : 'Inr', arg, ann: null };
    this.expect('as', `'as' and the sum type (${kw.text} t as T + U)`);
    const ann = this.type();
    return { tag: kw.text === 'inl' ? 'Inl' : 'Inr', arg, ann };
  }

  private lambda(): Term {
    const lt = this.next();
    if (this.level === 'arith') this.fail('the arithmetic language has no functions', lt);
    const binders: { name: string; ann: Type | null }[] = [];
    if (this.is('(')) {
      while (this.is('(')) {
        this.next();
        const names: string[] = [];
        while (this.peek().kind === 'ident') names.push(this.ident());
        if (names.length === 0) this.fail('expected a parameter name');
        this.expect(':', "':' and a type");
        const ann = this.type();
        this.expect(')');
        for (const name of names) binders.push({ name, ann });
      }
    } else {
      const names: string[] = [this.ident('a parameter name')];
      while (this.peek().kind === 'ident') names.push(this.ident());
      let ann: Type | null = null;
      if (this.is(':')) {
        const colon = this.next();
        if (this.level === 'untyped') this.fail('the untyped λ-calculus has no type annotations', colon);
        ann = this.type();
      }
      for (const name of names) binders.push({ name, ann });
    }
    this.expect('.', "'.' after the parameters");
    const body = this.term();
    return binders.reduceRight<Term>((b, { name, ann }) => lam(name, b, ann), body);
  }

  private typeLambda(): Term {
    this.next();
    if (this.sub) {
      const { names, bound } = this.boundedBinders();
      this.expect('.', "'.' after the type variables");
      this.tbound.push(...names);
      const body = this.term();
      this.tbound.length -= names.length;
      return names.reduceRight<Term>((b, param) => bound ? { tag: 'TAbs', param, bound, body: b } : { tag: 'TAbs', param, body: b }, body);
    }
    if (this.level === 'fomega') {
      const bs = this.binders();
      this.expect('.', "'.' after the type variables");
      this.tbound.push(...bs.map((b) => b.name));
      const body = this.term();
      this.tbound.length -= bs.length;
      return bs.reduceRight<Term>((b, { name, kind }) => kind.tag === 'Star' ? { tag: 'TAbs', param: name, body: b } : { tag: 'TAbs', param: name, kind, body: b }, body);
    }
    const names = [this.typeVarName()];
    while (this.peek().kind === 'ident') names.push(this.typeVarName());
    this.expect('.', "'.' after the type variables");
    this.tbound.push(...names);
    const body = this.term();
    this.tbound.length -= names.length;
    return names.reduceRight<Term>((b, param) => ({ tag: 'TAbs', param, body: b }), body);
  }

  private ifThenElse(): Term {
    this.next();
    const cond = this.term();
    this.expect('then', "'then'");
    const then = this.term();
    this.expect('else', "'else'");
    const els = this.term();
    return { tag: 'If', cond, then, else: els };
  }

  private application(): Term {
    let t = this.atom();
    for (;;) {
      if (hasTAbs(this.level) && this.is('[')) {
        this.next();
        const T = this.type();
        this.expect(']', "']' after the type argument");
        t = { tag: 'TApp', fn: t, arg: T };
      } else if (this.startsAtom()) t = app(t, this.atom());
      else if (this.startsOpenTerm()) return app(t, this.term()); // f λx. x  ≡  f (λx. x)
      else return t;
    }
  }

  private startsAtom(): boolean {
    const t = this.peek();
    if (this.is('{') && this.toks[this.i + 1]?.text === '*') return false; // a package, which extends to the right
    if (t.kind === 'ident' || t.kind === 'num') return true;
    const kws = this.rec ? ATOM_KEYWORDS_REC : this.sub ? ATOM_KEYWORDS_SUB : this.level === 'control' ? ATOM_KEYWORDS_CONTROL : this.level === 'ml' ? ATOM_KEYWORDS_ML : isF(this.level) ? ATOM_KEYWORDS_F : this.records ? ATOM_KEYWORDS_DATA : this.data ? ATOM_KEYWORDS_LOGIC : ATOM_KEYWORDS;
    return kws.some((k) => this.is(k));
  }

  private atom(): Term {
    let t = this.simpleAtom();
    while (this.records && this.is('.') && this.toks[this.i + 1]?.kind === 'ident') {
      this.next();
      t = { tag: 'Proj', arg: t, label: this.ident() };
    }
    return t;
  }

  private simpleAtom(): Term {
    const t = this.peek();
    if (t.kind === 'ident') {
      if (this.level === 'arith') this.fail(`the arithmetic language has no variables ('${t.text}')`);
      this.next();
      return v(t.text);
    }
    if (t.kind === 'num') {
      if (this.level === 'logic') this.fail('the logic level has no numbers: its types are propositions');
      this.next();
      const n = Number(t.text);
      if (n > 500) this.fail('numbers above 500 are not supported', t);
      return this.level === 'untyped' ? churchNumeral(n) : nat(n);
    }
    if (this.is('(')) {
      this.next();
      const e = this.term();
      if (this.data && this.is(',')) {
        this.next();
        const snd = this.term();
        this.expect(')');
        return { tag: 'Pair', fst: e, snd };
      }
      if (this.bidi && this.is(':')) {
        this.next();
        const ann = this.type();
        this.expect(')', "')' after the type");
        return { tag: 'Ascribe', arg: e, ann, colon: true };
      }
      this.expect(')', this.bidi ? "')', ',' or ':'" : this.data ? "')' or ','" : "')'");
      return e;
    }
    if (this.is('true')) { this.next(); return { tag: 'True' }; }
    if (this.is('false')) { this.next(); return { tag: 'False' }; }
    if ((this.data || this.sub) && this.is('unit')) { this.next(); return { tag: 'Unit' }; }
    if (this.sub && this.is('!')) {
      this.next();
      if (!this.startsAtom()) this.fail("'!' needs an argument: the reference to read");
      return { tag: 'Deref', arg: this.atom() };
    }
    if (isF(this.level) && this.is('eq')) { this.next(); return { tag: 'PolyEq' }; }
    if (this.records && this.is('{')) {
      this.next();
      const fields: { label: string; term: Term }[] = [];
      while (!this.is('}')) {
        const lt = this.peek();
        const label = this.ident('a field name');
        if (fields.some((f) => f.label === label)) this.fail(`the field '${label}' appears twice`, lt);
        this.expect('=', "'='");
        fields.push({ label, term: this.term() });
        if (!this.is('}')) this.expect(',', "',' or '}'");
      }
      this.next();
      return { tag: 'Record', fields };
    }
    const unary = this.rec ? UNARY_REC : this.sub ? UNARY_SUB : this.level === 'control' ? UNARY_CONTROL : isF(this.level) ? UNARY_F : this.records || this.level === 'ml' ? UNARY_DATA : this.data ? UNARY_LOGIC : UNARY;
    for (const [kw, tag] of unary) {
      if (this.is(kw)) {
        this.next();
        if (!this.startsAtom()) this.fail(`'${kw}' needs an argument`);
        return { tag, arg: this.atom() };
      }
    }
    return this.fail(`expected a term, found ${describe(t)}`);
  }
}

const UNARY = [['succ', 'Succ'], ['pred', 'Pred'], ['iszero', 'IsZero']] as const;
const UNARY_DATA = [...UNARY, ['fst', 'Fst'], ['snd', 'Snd'], ['fix', 'Fix']] as const;
const ATOM_KEYWORDS = ['(', 'true', 'false', 'succ', 'pred', 'iszero'];
const ATOM_KEYWORDS_DATA = [...ATOM_KEYWORDS, 'unit', '{', 'fst', 'snd', 'fix'];
const UNARY_LOGIC = [['fst', 'Fst'], ['snd', 'Snd']] as const;
const UNARY_CONTROL = [...UNARY_DATA, ['callcc', 'CallCC']] as const;
const ATOM_KEYWORDS_CONTROL = [...ATOM_KEYWORDS_DATA, 'callcc'];
const ATOM_KEYWORDS_LOGIC = ['(', 'unit', 'fst', 'snd'];
const ATOM_KEYWORDS_ML = [...ATOM_KEYWORDS, 'unit', 'fst', 'snd', 'fix'];
const ATOM_KEYWORDS_F = [...ATOM_KEYWORDS, 'unit', '{', 'fst', 'snd', 'eq'];
const UNARY_F = [...UNARY, ['fst', 'Fst'], ['snd', 'Snd']] as const;
const UNARY_SUB = [...UNARY, ['fix', 'Fix'], ['ref', 'Ref']] as const;
const ATOM_KEYWORDS_SUB = [...ATOM_KEYWORDS, 'unit', '{', 'fix', 'ref', '!'];
const UNARY_REC = [...UNARY_DATA, ['unfold', 'Unfold']] as const;
const ATOM_KEYWORDS_REC = [...ATOM_KEYWORDS_DATA, 'unfold'];

function describe(t: Token): string {
  return t.kind === 'eof' ? 'the end of the input' : `'${t.text}'`;
}

export interface Def {
  name: string; term: Term; line: number;
  /** Chapter 15: the signature, in let f : T = t. */
  ann?: Type;
}
export interface Program {
  defs: Def[];
  /** Type abbreviations `type N = T` (System F), already expanded in the terms. */
  types?: { name: string; type: Type; line: number }[];
  main: { term: Term; line: number } | null;
}

/** Parse a whole program. Throws `ParseError`. */
export function parseProgram(src: string, level: Level, opts: { open?: boolean } = {}): Program {
  const toks = tokenize(src, level);
  // Group tokens into items: an item starts with the first token of a non-indented line.
  const items: Token[][] = [];
  let lastLine = 0;
  for (const t of toks) {
    if (t.line !== lastLine && t.col === 0) items.push([]);
    if (items.length === 0) throw new ParseError('the first line of a program must not be indented', t.line, t.col);
    items[items.length - 1].push(t);
    lastLine = t.line;
  }

  const prog: Program = { defs: [], main: null };
  const defined = new Set<string>();
  const aliases = new Map<string, Type>();
  for (const [k, item] of items.entries()) {
    const last = item[item.length - 1];
    const end: Token = { kind: 'eof', text: '', line: last.line, col: last.col + last.text.length };
    const p = new Parser(item, level, end, aliases);
    const first = item[0];
    if (first.kind === 'kw' && first.text === 'type') {
      p.next();
      const nt = p.peek();
      const name = p.typeVarName();
      if (aliases.has(name)) throw new ParseError(`the type '${name}' is already defined`, nt.line, nt.col);
      // Fω: type Pair A B = T  is  type Pair = λA B. T
      const params = level === 'fomega' && !p.isNext('=') ? p.binders() : [];
      p.expect('=', params.length ? "'='" : "'=' (type definitions with parameters come in chapter 12)");
      const type = params.length ? p.withBound(params.map((b) => b.name), () => p.type()) : p.type();
      if (!p.atEnd()) p.fail(`unexpected ${describe(p.peek())}`);
      const free = [...ftvType(type)];
      if (level === 'rec' && free.includes(name)) throw new ParseError(`${name} can't refer to itself here: write a recursive type with mu, type ${name} = mu X. … X …`, nt.line, nt.col);
      // (in Fω, the kind checker reports unbound variables)
      if (free.length && level !== 'fomega') throw new ParseError(`a type abbreviation must be closed, but ${free[0]} is not bound (write forall ${free[0]}. …)`, nt.line, nt.col);
      const full = params.reduceRight<Type>((body, { name, kind }) => ({ tag: 'TyLam', name, kind, body }), type);
      aliases.set(name, full);
      (prog.types ??= []).push({ name, type: full, line: first.line });
      continue;
    }
    if (first.kind === 'kw' && first.text === 'let' && !isLetIn(item, level)) {
      p.next();
      const name = p.ident('a name to define');
      let ann: Type | undefined;
      if (level === 'bidi' && p.isNext(':')) { p.next(); ann = p.type(); }
      p.expect('=', level === 'bidi' ? "':' and a type, or '='" : "'='");
      const term = p.term();
      if (!p.atEnd()) p.fail(`unexpected ${describe(p.peek())}`);
      if (defined.has(name)) throw new ParseError(`'${name}' is already defined`, first.line, first.col);
      checkScope(term, defined, first.line);
      prog.defs.push({ name, term, line: first.line, ...(ann ? { ann } : {}) });
      defined.add(name);
    } else {
      if (level !== 'arith' && k !== items.length - 1) {
        throw new ParseError('only the last item of a program can be an expression (did you forget to indent a line, or to write let?)', first.line, first.col);
      }
      if (level === 'arith' && items.length > 1) {
        throw new ParseError('a program in this language is a single expression (indent continuation lines)', items[1][0].line, 0);
      }
      const term = p.term();
      if (!p.atEnd()) p.fail(`unexpected ${describe(p.peek())}`);
      if (!opts.open) checkScope(term, defined, first.line);
      prog.main = { term, line: first.line };
    }
  }
  return prog;
}

/** Is this item, which starts with `let`, a `let x = t in u` expression rather than a definition? */
function isLetIn(item: Token[], level: Level): boolean {
  if (level !== 'data' && level !== 'logic' && level !== 'control' && level !== 'ml' && level !== 'sub' && level !== 'rec' && level !== 'bidi' && !isF(level)) return false;
  // A definition's `let` is matched by no `in`: count lets and ins at the item's top level.
  let depth = 0;
  for (const t of item) {
    if (t.kind === 'kw' && t.text === 'let') depth++;
    if (t.kind === 'kw' && t.text === 'in') { depth--; if (depth === 0) return true; }
  }
  return false;
}

function checkScope(t: Term, defined: Set<string>, line: number) {
  for (const x of freeVars(t)) {
    if (!defined.has(x)) throw new ParseError(`'${x}' is not defined`, line, 0);
  }
}

/** Parse a single term (no definitions). Throws `ParseError`. With `open`, free variables are allowed. */
export function parseTerm(src: string, level: Level, opts: { open?: boolean } = {}): Term {
  const prog = parseProgram(src.replace(/\n/g, ' '), level, opts);
  if (!prog.main || prog.defs.length) throw new ParseError('expected a single term', 1, 0);
  return prog.main.term;
}

/** Parse a type. Throws `ParseError`. */
export function parseType(src: string, level: Level = 'stlc', aliases: ReadonlyMap<string, Type> = new Map()): Type {
  const toks = tokenize(src, level);
  const end: Token = { kind: 'eof', text: '', line: 1, col: src.length };
  const p = new Parser(toks, level, end, aliases);
  if (p.atEnd()) throw new ParseError('expected a type', 1, 0);
  const t = p.type();
  if (!p.atEnd()) throw new ParseError(`unexpected ${describe(toks[p.i])}`, 1, toks[p.i].col);
  return t;
}

export type ParseResult = { ok: true; program: Program } | { ok: false; error: ParseError };

export function tryParse(src: string, level: Level): ParseResult {
  try {
    return { ok: true, program: parseProgram(src, level) };
  } catch (e) {
    if (e instanceof ParseError) return { ok: false, error: e };
    throw e;
  }
}
