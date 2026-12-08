// Terms and types shared by every language level of the course.
//
// One AST serves the arithmetic language of chapter 1, the untyped λ-calculus of
// chapter 2, the simply typed λ-calculus of chapter 3 and its extension with data
// of chapter 4. A language level (see `Level`) says which constructs a program may use.

export type Type =
  | { tag: 'Bool' }
  | { tag: 'Nat' }
  | { tag: 'Unit' }
  | { tag: 'Empty' }
  /** chapter 13: the supertype of every type */
  | { tag: 'Top' }
  /** chapter 13: the type of a reference cell holding a T */
  | { tag: 'Ref'; arg: Type }
  /** A type variable: in chapter 6, an atomic proposition A, B, … */
  | { tag: 'Var'; name: string }
  | { tag: 'Arrow'; from: Type; to: Type }
  | { tag: 'Prod'; left: Type; right: Type }
  | { tag: 'Sum'; left: Type; right: Type }
  | { tag: 'Record'; fields: { label: string; type: Type }[] }
  /** chapter 9: the polymorphic type ∀X. T, which binds X in T. Chapter 12: X has a kind (absent: *). */
  | { tag: 'Forall'; name: string; body: Type; kind?: Kind; bound?: Type }
  /** chapter 11: the existential type ∃X. T, which binds X in T */
  | { tag: 'Exists'; name: string; body: Type; kind?: Kind }
  /** chapter 12: a type operator λX::K. T, a function from types to types */
  | { tag: 'TyLam'; name: string; kind: Kind; body: Type }
  /** chapter 12: the application of a type operator to a type, F T */
  | { tag: 'TyApp'; fn: Type; arg: Type }
  /** chapter 12: a type defined by `type Name = T`, unfolded only when needed */
  | { tag: 'Alias'; name: string }
  /** chapter 14: the recursive type μX. T, which binds X in T and stands for its own unfolding [X := μX. T] T */
  | { tag: 'Mu'; name: string; body: Type }
  /** chapter 15: the unknown type ? of gradual typing, consistent with every type */
  | { tag: 'Dyn' }
  /** chapter 12: not a type. The entry X::K of a type variable in a context; chapter 13: X <: bound. */
  | { tag: 'Kind'; kind: Kind; bound?: Type };

/** Kinds (chapter 12): * is the kind of the types of values, K₁ ⇒ K₂ the kind of type operators. */
export type Kind = { tag: 'Star' } | { tag: 'KArrow'; from: Kind; to: Kind };
export const STAR: Kind = { tag: 'Star' };
export const karrow = (from: Kind, to: Kind): Kind => ({ tag: 'KArrow', from, to });
export function kindEq(a: Kind = STAR, b: Kind = STAR): boolean {
  if (a.tag === 'Star' || b.tag === 'Star') return a.tag === b.tag;
  return b.tag === 'KArrow' && kindEq(a.from, b.from) && kindEq(a.to, b.to);
}

export type Term =
  | { tag: 'Var'; name: string }
  | { tag: 'Lam'; param: string; ann: Type | null; body: Term }
  | { tag: 'App'; fn: Term; arg: Term }
  | { tag: 'True' }
  | { tag: 'False' }
  | { tag: 'If'; cond: Term; then: Term; else: Term }
  | { tag: 'Zero' }
  | { tag: 'Succ'; arg: Term }
  | { tag: 'Pred'; arg: Term }
  | { tag: 'IsZero'; arg: Term }
  // chapter 4: data, let and fix
  | { tag: 'Unit' }
  | { tag: 'Pair'; fst: Term; snd: Term }
  | { tag: 'Fst'; arg: Term }
  | { tag: 'Snd'; arg: Term }
  /** The annotation is the sum type; it is optional (null) only at the ml level, where it is inferred. */
  | { tag: 'Inl'; arg: Term; ann: Type | null }
  | { tag: 'Inr'; arg: Term; ann: Type | null }
  | { tag: 'Case'; scrut: Term; lx: string; left: Term; rx: string; right: Term }
  | { tag: 'Record'; fields: { label: string; term: Term }[] }
  | { tag: 'Proj'; arg: Term; label: string }
  | { tag: 'Let'; name: string; value: Term; body: Term }
  | { tag: 'Fix'; arg: Term }
  // chapter 6: the empty type's eliminator
  | { tag: 'Absurd'; arg: Term; ann: Type }
  // chapter 7: control. `abort` only appears during evaluation, inside the continuations made by callcc.
  | { tag: 'CallCC'; arg: Term }
  | { tag: 'Abort'; arg: Term; ann: Type }
  // chapter 9: System F. ΛX. t abstracts over a type, t [T] applies to a type.
  | { tag: 'TAbs'; param: string; body: Term; kind?: Kind; bound?: Type }
  | { tag: 'TApp'; fn: Term; arg: Type }
  // chapter 10: a primitive that is not part of System F. `eq [T] a b` compares two values of
  // any type, like OCaml's polymorphic (=): it looks at its arguments, which breaks parametricity.
  | { tag: 'PolyEq' }
  // chapter 11: existential types. {*T, t} as ∃X. U packs the witness type T with t : [X := T] U;
  // let {X, x} = t in u opens a package: X is a new abstract type and x : U.
  | { tag: 'Pack'; witness: Type; arg: Term; ann: Type }
  | { tag: 'Unpack'; tyName: string; name: string; value: Term; body: Term }
  // chapter 13: ascription t as T, and references. A location only appears during evaluation;
  // it carries the type of its cell (the store typing Σ(l)), so that intermediate terms can be typed.
  // `colon`: written (t : T), as in chapter 15, rather than t as T.
  | { tag: 'Ascribe'; arg: Term; ann: Type; colon?: boolean }
  // `ann` on ref t is the type of the new cell, which the type checker can fill in (see subtype.ts).
  | { tag: 'Ref'; arg: Term; ann?: Type }
  | { tag: 'Deref'; arg: Term }
  | { tag: 'Assign'; target: Term; value: Term }
  | { tag: 'Loc'; n: number; ann?: Type }
  // chapter 14: iso-recursive types. fold t as μX. T turns a [X := μX. T] T into a μX. T; unfold undoes it.
  | { tag: 'Fold'; arg: Term; ann: Type }
  | { tag: 'Unfold'; arg: Term }
  // chapter 15: gradual typing. A cast ⟨to ⇐ from⟩ t checks at run time that t, of type `from`, fits `to`;
  // when it doesn't, the program stops with blame on the cast's label. Both only come from elaboration.
  | { tag: 'Cast'; arg: Term; from: Type; to: Type; label: string }
  | { tag: 'Blame'; label: string; ann: Type };

/**
 * - `arith`: booleans and natural numbers only (chapter 1).
 * - `untyped`: the pure λ-calculus with top-level definitions; numerals are Church numerals (chapter 2).
 * - `stlc`: λ-terms with type annotations, booleans and naturals (chapter 3).
 * - `data`: the STLC with unit, pairs, sums, records, `let` and `fix` (chapter 4).
 * - `logic`: propositions as types (chapter 6): type variables, unit, pairs, sums, the empty
 *   type and `absurd`, `let`; no booleans, numbers or `fix`.
 * - `control`: everything in `data` and `logic`, plus `callcc` (chapter 7).
 * - `systemf`: System F (chapter 9): the `data` level without records and fix, plus type
 *   abstraction ΛX. t, type application t [T] and the types ∀X. T. Types are annotated.
 *   Chapter 11 adds records, the types ∃X. T, packages {*T, t} as ∃X. U and let {X, x} = t in u.
 * - `fomega`: System Fω (chapter 12): the systemf level, plus type operators λX. T, their
 *   application F T, kinds (X::K on the binders of λ, ∀, ∃ and Λ), and `type` definitions with
 *   parameters, which stay as names in the program and are unfolded by the type checker.
 * - `sub`: subtyping (chapter 13): booleans, naturals, unit, records, `let` and `fix`, the type Top,
 *   ascription `t as T`, references (`ref t`, `!t`, `t := u`, the type Ref T), and bounded
 *   quantification: ΛX <: T. t, t [T] and ∀X <: T. U (kernel F<:).
 * - `rec`: recursive types (chapter 14): the `data` level, plus type variables, the types μX. T,
 *   `fold t as T` and `unfold t`, and type abbreviations `type N = T`.
 * - `bidi`: bidirectional type checking (chapter 15): the `data` level, where λ parameters and
 *   injections need no annotation when the type is known from the context, plus ascription
 *   `(t : T)`, signatures `let f : T = t`, type abbreviations, and the unknown type `?` (gradual typing).
 * - `ml`: the core of ML (chapter 8): `data` without records, where type annotations are
 *   optional and types are inferred; annotations may use type variables 'a, 'b, ….
 */
export type Level = 'arith' | 'untyped' | 'stlc' | 'data' | 'logic' | 'control' | 'ml' | 'systemf' | 'fomega' | 'sub' | 'rec' | 'bidi';

// ---------- constructors ----------

export const Bool: Type = { tag: 'Bool' };
export const Nat: Type = { tag: 'Nat' };
export const Unit: Type = { tag: 'Unit' };
export const Empty: Type = { tag: 'Empty' };
export const Top: Type = { tag: 'Top' };
export const tvar = (name: string): Type => ({ tag: 'Var', name });
export const arrow = (from: Type, to: Type): Type => ({ tag: 'Arrow', from, to });
export const prod = (left: Type, right: Type): Type => ({ tag: 'Prod', left, right });
export const sum = (left: Type, right: Type): Type => ({ tag: 'Sum', left, right });

export const v = (name: string): Term => ({ tag: 'Var', name });
export const lam = (param: string, body: Term, ann: Type | null = null): Term => ({ tag: 'Lam', param, ann, body });
export const app = (fn: Term, ...args: Term[]): Term => args.reduce<Term>((f, a) => ({ tag: 'App', fn: f, arg: a }), fn);
export const tru: Term = { tag: 'True' };
export const fls: Term = { tag: 'False' };
export const zero: Term = { tag: 'Zero' };
export const ite = (cond: Term, then: Term, els: Term): Term => ({ tag: 'If', cond, then, else: els });
export const succ = (arg: Term): Term => ({ tag: 'Succ', arg });
export const pred = (arg: Term): Term => ({ tag: 'Pred', arg });
export const iszero = (arg: Term): Term => ({ tag: 'IsZero', arg });

/** The numeral `succ (succ … 0)`. */
export function nat(n: number): Term {
  let t = zero;
  for (let i = 0; i < n; i++) t = succ(t);
  return t;
}

/** The Church numeral λf. λx. f (f … x). */
export function churchNumeral(n: number): Term {
  let body: Term = v('x');
  for (let i = 0; i < n; i++) body = app(v('f'), body);
  return lam('f', lam('x', body));
}

// ---------- types ----------

/** Equality of types, up to the names of the variables bound by ∀ (α-equivalence). */
export function typeEq(a: Type, b: Type): boolean {
  return typeEqIn(a, b, new Map(), new Map(), 0);
}

function typeEqIn(a: Type, b: Type, ea: Map<string, number>, eb: Map<string, number>, depth: number): boolean {
  const typeEq = (x: Type, y: Type) => typeEqIn(x, y, ea, eb, depth);
  switch (a.tag) {
    case 'Mu':
      return b.tag === 'Mu' && typeEqIn(a.body, b.body, new Map(ea).set(a.name, depth), new Map(eb).set(b.name, depth), depth + 1);
    case 'Forall': case 'Exists': case 'TyLam': {
      if (b.tag !== a.tag || !kindEq(a.kind, (b as typeof a).kind)) return false;
      if (a.tag === 'Forall' && !boundEq(a.bound, (b as typeof a).bound, (x, y) => typeEq(x, y))) return false;
      return typeEqIn(a.body, (b as typeof a).body, new Map(ea).set(a.name, depth), new Map(eb).set((b as typeof a).name, depth), depth + 1);
    }
    case 'TyApp': return b.tag === 'TyApp' && typeEq(a.fn, b.fn) && typeEq(a.arg, b.arg);
    case 'Alias': return b.tag === 'Alias' && a.name === b.name;
    case 'Kind': return b.tag === 'Kind' && kindEq(a.kind, b.kind);
    case 'Ref': return b.tag === 'Ref' && typeEq(a.arg, b.arg);
    case 'Arrow': return b.tag === 'Arrow' && typeEq(a.from, b.from) && typeEq(a.to, b.to);
    case 'Prod': case 'Sum': return b.tag === a.tag && typeEq(a.left, b.left) && typeEq(a.right, b.right);
    case 'Record': // records are equal when they have the same fields in the same order
      return b.tag === 'Record' && a.fields.length === b.fields.length &&
        a.fields.every((f, i) => f.label === b.fields[i].label && typeEq(f.type, b.fields[i].type));
    case 'Var': {
      if (b.tag !== 'Var') return false;
      const i = ea.get(a.name), j = eb.get(b.name);
      return i === undefined && j === undefined ? a.name === b.name : i === j;
    }
    default: return a.tag === b.tag;
  }
}

/** Two bounds of ∀ (chapter 13), where no bound means Top. */
function boundEq(a: Type | undefined, b: Type | undefined, eq: (x: Type, y: Type) => boolean): boolean {
  return eq(a ?? Top, b ?? Top);
}

// ---------- type variables and type substitution (chapter 9) ----------

/** The free type variables of a type. */
export function ftvType(T: Type, out = new Set<string>(), bound: ReadonlySet<string> = new Set()): Set<string> {
  switch (T.tag) {
    case 'Var': if (!bound.has(T.name)) out.add(T.name); break;
    case 'Arrow': ftvType(T.from, out, bound); ftvType(T.to, out, bound); break;
    case 'Prod': case 'Sum': ftvType(T.left, out, bound); ftvType(T.right, out, bound); break;
    case 'Record': for (const f of T.fields) ftvType(f.type, out, bound); break;
    case 'Forall': case 'Exists': case 'TyLam':
      if (T.tag === 'Forall' && T.bound) ftvType(T.bound, out, bound);
      ftvType(T.body, out, new Set([...bound, T.name])); break;
    case 'Mu': ftvType(T.body, out, new Set([...bound, T.name])); break;
    case 'TyApp': ftvType(T.fn, out, bound); ftvType(T.arg, out, bound); break;
    case 'Ref': ftvType(T.arg, out, bound); break;
  }
  return out;
}

/** Every type variable name in T, free or bound. */
function typeNamesIn(T: Type, out: Set<string>): Set<string> {
  switch (T.tag) {
    case 'Var': out.add(T.name); break;
    case 'Arrow': typeNamesIn(T.from, out); typeNamesIn(T.to, out); break;
    case 'Prod': case 'Sum': typeNamesIn(T.left, out); typeNamesIn(T.right, out); break;
    case 'Record': for (const f of T.fields) typeNamesIn(f.type, out); break;
    case 'Mu': out.add(T.name); typeNamesIn(T.body, out); break;
    case 'Forall': case 'Exists': case 'TyLam': out.add(T.name); if (T.tag === 'Forall' && T.bound) typeNamesIn(T.bound, out); typeNamesIn(T.body, out); break;
    case 'TyApp': typeNamesIn(T.fn, out); typeNamesIn(T.arg, out); break;
    case 'Ref': typeNamesIn(T.arg, out); break;
  }
  return out;
}

/** A name for a type variable, X → X₁, X₂, …, not in `avoid`. */
export function freshTypeName(base: string, avoid: ReadonlySet<string>): string {
  return fresh(base, avoid);
}

/** Capture-avoiding substitution [X := U] T. A ∀ that would capture a free variable of U is renamed. */
export function substTy(T: Type, X: string, U: Type, fvU: ReadonlySet<string> = ftvType(U)): Type {
  switch (T.tag) {
    case 'Var': return T.name === X ? U : T;
    case 'Arrow': return arrow(substTy(T.from, X, U, fvU), substTy(T.to, X, U, fvU));
    case 'Prod': case 'Sum': return { tag: T.tag, left: substTy(T.left, X, U, fvU), right: substTy(T.right, X, U, fvU) };
    case 'Record': return { tag: 'Record', fields: T.fields.map((f) => ({ label: f.label, type: substTy(f.type, X, U, fvU) })) };
    case 'Mu': {
      if (T.name === X || !ftvType(T.body).has(X)) return T;
      if (!fvU.has(T.name)) return { ...T, body: substTy(T.body, X, U, fvU) };
      const Y = freshTypeName(T.name, new Set([...fvU, ...typeNamesIn(T.body, new Set()), X]));
      return { ...T, name: Y, body: substTy(substTy(T.body, T.name, tvar(Y)), X, U, fvU) };
    }
    case 'Forall': case 'Exists': case 'TyLam': {
      // chapter 13: the bound of ∀X <: B. T is outside the scope of X
      const B = T.tag === 'Forall' && T.bound ? { bound: substTy(T.bound, X, U, fvU) } : {};
      if (T.name === X || !ftvType(T.body).has(X)) return { ...T, ...B };
      if (!fvU.has(T.name)) return { ...T, ...B, body: substTy(T.body, X, U, fvU) };
      const Y = freshTypeName(T.name, new Set([...fvU, ...typeNamesIn(T.body, new Set()), X]));
      return { ...T, ...B, name: Y, body: substTy(substTy(T.body, T.name, tvar(Y)), X, U, fvU) };
    }
    case 'TyApp': return { tag: 'TyApp', fn: substTy(T.fn, X, U, fvU), arg: substTy(T.arg, X, U, fvU) };
    case 'Ref': return { tag: 'Ref', arg: substTy(T.arg, X, U, fvU) };
    default: return T;
  }
}

/** Every type variable name in the annotations of t, and those bound by Λ. */
function typeNamesInTerm(t: Term, out: Set<string>): Set<string> {
  if (t.tag === 'TAbs') { out.add(t.param); if (t.bound) typeNamesIn(t.bound, out); }
  if ((t.tag === 'Ascribe' || t.tag === 'Loc' || t.tag === 'Ref' || t.tag === 'Fold') && t.ann) typeNamesIn(t.ann, out);
  if (t.tag === 'TApp') typeNamesIn(t.arg, out);
  if (t.tag === 'Pack') { typeNamesIn(t.witness, out); typeNamesIn(t.ann, out); }
  if (t.tag === 'Unpack') out.add(t.tyName);
  if ((t.tag === 'Lam' || t.tag === 'Inl' || t.tag === 'Inr' || t.tag === 'Absurd' || t.tag === 'Abort') && t.ann) typeNamesIn(t.ann, out);
  for (const c of children(t)) typeNamesInTerm(c, out);
  return out;
}

/** Capture-avoiding substitution [X := U] in the types inside a term (E-TAppTAbs). A Λ that would capture is renamed. */
export function substTyInTerm(t: Term, X: string, U: Type, fvU: ReadonlySet<string> = ftvType(U)): Term {
  const ty = (T: Type) => substTy(T, X, U, fvU);
  const go = (t: Term): Term => {
    switch (t.tag) {
      case 'Lam': return { ...t, ann: t.ann && ty(t.ann), body: go(t.body) };
      case 'Inl': case 'Inr': return { ...t, ann: t.ann && ty(t.ann), arg: go(t.arg) };
      case 'Absurd': case 'Abort': return { ...t, ann: ty(t.ann), arg: go(t.arg) };
      case 'TApp': return { tag: 'TApp', fn: go(t.fn), arg: ty(t.arg) };
      case 'Ascribe': case 'Fold': return { ...t, ann: ty(t.ann), arg: go(t.arg) };
      case 'Loc': return t.ann ? { ...t, ann: ty(t.ann) } : t;
      case 'Ref': return t.ann ? { ...t, ann: ty(t.ann), arg: go(t.arg) } : { ...t, arg: go(t.arg) };
      case 'TAbs': {
        const B = t.bound ? { bound: ty(t.bound) } : {};
        if (t.param === X) return { ...t, ...B };
        if (!fvU.has(t.param)) return { ...t, ...B, body: go(t.body) };
        const Y = freshTypeName(t.param, new Set([...fvU, ...typeNamesInTerm(t.body, new Set()), X]));
        return { ...t, ...B, param: Y, body: go(substTyInTerm(t.body, t.param, tvar(Y))) };
      }
      case 'Pack': return { tag: 'Pack', witness: ty(t.witness), arg: go(t.arg), ann: ty(t.ann) };
      case 'Unpack': {
        // X is bound in the body only
        const value = go(t.value);
        if (t.tyName === X) return { ...t, value };
        if (!fvU.has(t.tyName)) return { ...t, value, body: go(t.body) };
        const Y = freshTypeName(t.tyName, new Set([...fvU, ...typeNamesInTerm(t.body, new Set()), X]));
        return { ...t, tyName: Y, value, body: go(substTyInTerm(t.body, t.tyName, tvar(Y))) };
      }
      default: return withChildren(t, children(t).map(go));
    }
  };
  return go(t);
}

// ---------- traversal ----------

/** The immediate subterms, in the order used by paths. */
export function children(t: Term): Term[] {
  switch (t.tag) {
    case 'Lam': return [t.body];
    case 'App': return [t.fn, t.arg];
    case 'If': return [t.cond, t.then, t.else];
    case 'Succ': case 'Pred': case 'IsZero': case 'Fst': case 'Snd': case 'Inl': case 'Inr': case 'Proj': case 'Fix': case 'Absurd': case 'CallCC': case 'Abort': case 'Pack':
    case 'Ascribe': case 'Ref': case 'Deref': case 'Fold': case 'Unfold': case 'Cast': return [t.arg];
    case 'Assign': return [t.target, t.value];
    case 'TAbs': return [t.body];
    case 'TApp': return [t.fn];
    case 'Pair': return [t.fst, t.snd];
    case 'Case': return [t.scrut, t.left, t.right];
    case 'Record': return t.fields.map((f) => f.term);
    case 'Let': case 'Unpack': return [t.value, t.body];
    default: return [];
  }
}

/** Rebuild `t` with new immediate subterms (same order as `children`). */
export function withChildren(t: Term, kids: Term[]): Term {
  switch (t.tag) {
    case 'Lam': return { ...t, body: kids[0] };
    case 'App': return { tag: 'App', fn: kids[0], arg: kids[1] };
    case 'If': return { tag: 'If', cond: kids[0], then: kids[1], else: kids[2] };
    case 'Succ': case 'Pred': case 'IsZero': case 'Fst': case 'Snd': case 'Fix': case 'CallCC': case 'Deref': case 'Unfold': return { tag: t.tag, arg: kids[0] };
    case 'Inl': case 'Inr': case 'Proj': case 'Absurd': case 'Abort': case 'Pack': case 'Ascribe': case 'Ref': case 'Fold': case 'Cast': return { ...t, arg: kids[0] };
    case 'Assign': return { tag: 'Assign', target: kids[0], value: kids[1] };
    case 'Pair': return { tag: 'Pair', fst: kids[0], snd: kids[1] };
    case 'Case': return { ...t, scrut: kids[0], left: kids[1], right: kids[2] };
    case 'Record': return { tag: 'Record', fields: t.fields.map((f, i) => ({ label: f.label, term: kids[i] })) };
    case 'Let': case 'Unpack': return { ...t, value: kids[0], body: kids[1] };
    case 'TAbs': return { ...t, body: kids[0] };
    case 'TApp': return { ...t, fn: kids[0] };
    default: return t;
  }
}

/** For each child (same order as `children`), the variable it binds, or null. */
export function binders(t: Term): (string | null)[] {
  switch (t.tag) {
    case 'Lam': return [t.param];
    case 'Let': case 'Unpack': return [null, t.name];
    case 'Case': return [null, t.lx, t.rx];
    default: return children(t).map(() => null);
  }
}

/** `t` with the variable bound in child `i` renamed to `name` (the child itself is not changed). */
function rebind(t: Term, i: number, name: string): Term {
  switch (t.tag) {
    case 'Lam': return { ...t, param: name };
    case 'Let': case 'Unpack': return { ...t, name };
    case 'Case': return i === 1 ? { ...t, lx: name } : { ...t, rx: name };
    default: return t;
  }
}

/** A path is the list of child indices from the root to a subterm. */
export type Path = number[];

export function subtermAt(t: Term, path: Path): Term {
  for (const i of path) t = children(t)[i];
  return t;
}

export function replaceAt(t: Term, path: Path, s: Term): Term {
  if (path.length === 0) return s;
  const kids = children(t).slice();
  kids[path[0]] = replaceAt(kids[path[0]], path.slice(1), s);
  return withChildren(t, kids);
}

export function size(t: Term): number {
  let n = 1;
  for (const c of children(t)) n += size(c);
  return n;
}

// ---------- variables ----------

// Terms are immutable, so free variables can be cached per node.
const fvCache = new WeakMap<Term, ReadonlySet<string>>();

/** The free variables of `t` (cached; don't mutate the result). */
export function fv(t: Term): ReadonlySet<string> {
  let r = fvCache.get(t);
  if (r) return r;
  if (t.tag === 'Var') r = new Set([t.name]);
  else {
    const kids = children(t), bs = binders(t);
    const of = (i: number): ReadonlySet<string> => {
      const c = fv(kids[i]), b = bs[i];
      if (b === null || !c.has(b)) return c;
      const s = new Set(c); s.delete(b); return s;
    };
    if (kids.length === 0) r = new Set();
    else if (kids.length === 1) r = of(0);
    else { const s = new Set<string>(); for (let i = 0; i < kids.length; i++) for (const x of of(i)) s.add(x); r = s; }
  }
  fvCache.set(t, r);
  return r;
}

export function freeVars(t: Term): Set<string> {
  return new Set(fv(t));
}

/** All variable names occurring in `t`, bound or free. */
export function allNames(t: Term, out = new Set<string>()): Set<string> {
  if (t.tag === 'Var') out.add(t.name);
  for (const b of binders(t)) if (b !== null) out.add(b);
  for (const c of children(t)) allNames(c, out);
  return out;
}

const SUB = '₀₁₂₃₄₅₆₇₈₉';
export const toSub = (n: number) => String(n).split('').map((d) => SUB[+d]).join('');

/** A variant of `base` (x → x₁, x₂, …) not in `avoid`. */
export function fresh(base: string, avoid: ReadonlySet<string>): string {
  const root = base.replace(/[₀-₉]+$/, '');
  for (let i = 1; ; i++) {
    const name = root + toSub(i);
    if (!avoid.has(name)) return name;
  }
}

/** A renaming made during substitution to avoid capturing a free variable. */
export interface Renaming { from: string; to: string }

/**
 * Capture-avoiding substitution [x ↦ s] t.
 * Bound variables of `t` that would capture a free variable of `s` are renamed;
 * the renamings are appended to `renamings`.
 */
export function subst(t: Term, x: string, s: Term, renamings: Renaming[] = [], fvS: ReadonlySet<string> = fv(s)): Term {
  if (!fv(t).has(x)) return t; // nothing to substitute here: share the subterm
  if (t.tag === 'Var') return s; // t is x itself
  const bs = binders(t);
  let node: Term = t;
  const kids = children(t).map((c, i) => {
    const b = bs[i];
    if (b === null) return subst(c, x, s, renamings, fvS);
    if (b === x) return c; // x is shadowed in this child
    if (!fvS.has(b) || !fv(c).has(x)) return subst(c, x, s, renamings, fvS);
    // b would capture a free variable of s: rename it first.
    const y = fresh(b, new Set([...fvS, ...fv(c), ...allNames(c), x]));
    renamings.push({ from: b, to: y });
    node = rebind(node, i, y);
    return subst(subst(c, b, v(y)), x, s, renamings, fvS);
  });
  return withChildren(node, kids);
}

/** α-equivalence: equal up to the names of bound variables. */
export function alphaEq(a: Term, b: Term): boolean {
  const go = (a: Term, b: Term, ea: Map<string, number>, eb: Map<string, number>, depth: number): boolean => {
    if (a.tag !== b.tag) return false;
    switch (a.tag) {
      case 'Var': {
        const bb = b as typeof a;
        const ia = ea.get(a.name), ib = eb.get(bb.name);
        if (ia === undefined && ib === undefined) return a.name === bb.name;
        return ia === ib;
      }
      default: {
        if (!sameNode(a, b)) return false;
        const ka = children(a), kb = children(b), ba = binders(a), bb = binders(b);
        return ka.every((c, i) => {
          const x = ba[i], y = bb[i];
          if (x === null || y === null) return go(c, kb[i], ea, eb, depth);
          return go(c, kb[i], new Map(ea).set(x, depth), new Map(eb).set(y, depth), depth + 1);
        });
      }
    }
  };
  return go(a, b, new Map(), new Map(), 0);
}

/** Same constructor and same non-term data (annotations, labels), ignoring children and bound names. */
function sameNode(a: Term, b: Term): boolean {
  if (a.tag !== b.tag) return false;
  switch (a.tag) {
    case 'Lam': {
      const bb = b as typeof a;
      return a.ann === null ? bb.ann === null : bb.ann !== null && typeEq(a.ann, bb.ann);
    }
    case 'Inl': case 'Inr': case 'Absurd': case 'Abort': {
      const x = a.ann, y = (b as typeof a).ann;
      return x === null || y === null ? x === y : typeEq(x, y);
    }
    case 'Proj': return a.label === (b as typeof a).label;
    case 'TApp': return typeEq(a.arg, (b as typeof a).arg);
    case 'TAbs': return a.param === (b as typeof a).param;
    case 'Ascribe': case 'Fold': return typeEq(a.ann, (b as typeof a).ann);
    case 'Loc': return a.n === (b as typeof a).n;
    case 'Cast': return typeEq(a.from, (b as typeof a).from) && typeEq(a.to, (b as typeof a).to);
    case 'Blame': return a.label === (b as typeof a).label;
    case 'Pack': return typeEq(a.witness, (b as typeof a).witness) && typeEq(a.ann, (b as typeof a).ann);
    case 'Unpack': return a.tyName === (b as typeof a).tyName;
    case 'Record': {
      const bb = b as typeof a;
      return a.fields.length === bb.fields.length && a.fields.every((f, i) => f.label === bb.fields[i].label);
    }
    default: return children(a).length === children(b).length;
  }
}

/** If `t` is succ^n 0, return n. */
export function numeralValue(t: Term): number | null {
  let n = 0;
  while (t.tag === 'Succ') { t = t.arg; n++; }
  return t.tag === 'Zero' ? n : null;
}

/** Type erasure (chapter 9): remove Λs, type applications and every annotation, and packages (chapter 11). */
export function erase(t: Term): Term {
  switch (t.tag) {
    case 'TAbs': return erase(t.body);
    case 'TApp': return erase(t.fn);
    case 'Lam': return { tag: 'Lam', param: t.param, ann: null, body: erase(t.body) };
    case 'Inl': case 'Inr': return { tag: t.tag, arg: erase(t.arg), ann: null };
    // a package is its implementation; opening one is a let
    case 'Pack': return erase(t.arg);
    case 'Ascribe': return erase(t.arg);
    // chapter 14: fold and unfold do nothing at run time
    case 'Fold': case 'Unfold': return erase(t.arg);
    case 'Cast': return erase(t.arg);
    case 'Unpack': return { tag: 'Let', name: t.name, value: erase(t.value), body: erase(t.body) };
    default: return withChildren(t, children(t).map(erase));
  }
}
