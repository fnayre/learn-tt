// Type inference for the core of ML (chapter 8): Hindley–Milner.
//
// Two implementations of the same idea, for two purposes.
//
// 1. `generate` and `solve` split inference in two phases, as in the chapter's text: walk
//    the term once and collect equations between types with unknowns (type variables),
//    then solve them by unification, one rule at a time. `let` is monomorphic here: it is
//    treated like (λx. u) t. Definitions above the expression keep their polymorphic types.
//
// 2. `inferProgram` is algorithm W, with let-polymorphism: it unifies as it goes, generalizes
//    the type of each `let` and each definition into a type scheme ∀α. T, and instantiates
//    a scheme with fresh variables each time a variable is used. It returns derivation
//    trees, like the checker of chapter 3, with every unknown replaced by its solution.

import type { Program } from './parser';
import { print, printType } from './print';
import { type Path, type Term, type Type, Bool, Nat, Unit, arrow, numeralValue, prod, sum, toSub, tvar, typeEq } from './syntax';
import type { Derivation, ItemResult } from './typecheck';

/** A type scheme ∀vars. type. A type is a scheme with no variables. */
export interface Scheme { vars: string[]; type: Type }

// ---------- type variables ----------

// σ and τ are kept for substitutions and types, λ and ο are hard to read.
const GREEK = 'αβγδεζηθικμνξπρυφχψω';

/** The i-th name in α, β, γ, …, ω, α₁, β₁, … */
export function greek(i: number): string {
  const n = GREEK.length;
  return GREEK[i % n] + (i >= n ? toSub(Math.floor(i / n)) : '');
}

/** The type variables of T, in order of first appearance (left to right). */
export function ftv(T: Type, out: string[] = []): string[] {
  switch (T.tag) {
    case 'Var': if (!out.includes(T.name)) out.push(T.name); break;
    case 'Arrow': ftv(T.from, out); ftv(T.to, out); break;
    case 'Prod': case 'Sum': ftv(T.left, out); ftv(T.right, out); break;
    case 'Record': for (const f of T.fields) ftv(f.type, out); break;
  }
  return out;
}

export function occurs(name: string, T: Type): boolean {
  return ftv(T).includes(name);
}

/** Apply a substitution, following chains (α ↦ β, β ↦ Nat) to the end. */
export function applySubst(S: ReadonlyMap<string, Type>, T: Type): Type {
  switch (T.tag) {
    case 'Var': { const U = S.get(T.name); return U ? applySubst(S, U) : T; }
    case 'Arrow': return arrow(applySubst(S, T.from), applySubst(S, T.to));
    case 'Prod': case 'Sum': return { tag: T.tag, left: applySubst(S, T.left), right: applySubst(S, T.right) };
    case 'Record': return { tag: 'Record', fields: T.fields.map((f) => ({ label: f.label, type: applySubst(S, f.type) })) };
    default: return T;
  }
}

/** Simultaneous substitution: replace each variable in S by its image, once (no chains). */
export function substSim(S: ReadonlyMap<string, Type>, T: Type): Type {
  switch (T.tag) {
    case 'Var': return S.get(T.name) ?? T;
    case 'Arrow': return arrow(substSim(S, T.from), substSim(S, T.to));
    case 'Prod': case 'Sum': return { tag: T.tag, left: substSim(S, T.left), right: substSim(S, T.right) };
    case 'Record': return { tag: 'Record', fields: T.fields.map((f) => ({ label: f.label, type: substSim(S, f.type) })) };
    default: return T;
  }
}

/** Replace the variable `name` by U in T, once (U may contain `name`). */
export function substOnce(name: string, U: Type, T: Type): Type {
  switch (T.tag) {
    case 'Var': return T.name === name ? U : T;
    case 'Arrow': return arrow(substOnce(name, U, T.from), substOnce(name, U, T.to));
    case 'Prod': case 'Sum': return { tag: T.tag, left: substOnce(name, U, T.left), right: substOnce(name, U, T.right) };
    default: return T;
  }
}

/** Rename type variables: those in `names` get their new name, the others are kept. */
export function renameType(T: Type, names: ReadonlyMap<string, string>): Type {
  return substSim(new Map([...names].map(([a, b]) => [a, tvar(b)])), T);
}

export function printScheme(s: Scheme): string {
  const vars = s.vars.filter((x) => occurs(x, s.type));
  return (vars.length ? `∀${vars.join(' ')}. ` : '') + printType(s.type);
}

/** A scheme with its variables renamed α, β, … in order of appearance. */
export function canonicalScheme(s: Scheme): Scheme {
  const vars = ftv(s.type).filter((x) => s.vars.includes(x));
  const names = new Map(vars.map((x, i) => [x, greek(i)]));
  return { vars: vars.map((x) => names.get(x)!), type: renameType(s.type, names) };
}

/** Is `b` an instance of the scheme `a` (b = σ(a.type) for some σ on a's variables)? */
export function isInstance(a: Scheme, b: Type): boolean {
  const S = new Map<string, Type>();
  const go = (x: Type, y: Type): boolean => {
    if (x.tag === 'Var' && a.vars.includes(x.name)) {
      const prev = S.get(x.name);
      if (prev) return typeEq(prev, y);
      S.set(x.name, y);
      return true;
    }
    if (x.tag !== y.tag) return false;
    switch (x.tag) {
      case 'Arrow': return go(x.from, (y as typeof x).from) && go(x.to, (y as typeof x).to);
      case 'Prod': case 'Sum': return go(x.left, (y as typeof x).left) && go(x.right, (y as typeof x).right);
      default: return typeEq(x, y);
    }
  };
  return go(a.type, b);
}

// ---------- phase 1: constraint generation ----------

export interface Constraint {
  left: Type;
  right: Type;
  /** The subterm whose typing rule produced this equation (for decomposed equations, the original one's). */
  path: Path;
  rule: string;
  /** Why the rule asks for this equation, in words. */
  why: string;
}

export interface Constraints {
  /** The type of the whole term, in terms of the unknowns. */
  type: Type | null;
  constraints: Constraint[];
  /** Each subterm's type, in terms of the unknowns, in reading order. */
  types: { path: Path; type: Type }[];
  /** The unknowns introduced, with the reason for each. */
  unknowns: { name: string; path: Path; why: string }[];
  /** Does the term contain a `let … in …`, which is treated like (λx. u) t? */
  hasLet: boolean;
  error?: string;
}

const short = (t: Term, n = 28) => { const s = print(t); return s.length > n ? s.slice(0, n - 1) + '…' : s; };

/** Collect the equations a term's typing rules ask for. `globals`: the schemes of the definitions above. */
export function generate(t: Term, globals: ReadonlyMap<string, Scheme | null> = new Map()): Constraints {
  const out: Constraints = { type: null, constraints: [], types: [], unknowns: [], hasLet: false };
  let n = 0;
  const fresh = (path: Path, why: string): Type => {
    const name = greek(n++);
    out.unknowns.push({ name, path, why });
    return tvar(name);
  };
  const named = new Map<string, Type>(); // 'a in annotations: one unknown per name
  const ann = (T: Type, path: Path): Type => {
    const S = new Map<string, Type>();
    for (const x of ftv(T)) {
      if (!named.has(x)) named.set(x, fresh(path, `the type variable ${x} of an annotation`));
      S.set(x, named.get(x)!);
    }
    return substSim(S, T);
  };
  const eq = (left: Type, right: Type, path: Path, rule: string, why: string) => out.constraints.push({ left, right, path, rule, why });

  const go = (t: Term, env: ReadonlyMap<string, Type>, path: Path): Type => {
    const at = (i: number) => [...path, i];
    let T: Type;
    switch (t.tag) {
      case 'True': case 'False': T = Bool; break;
      case 'Zero': T = Nat; break;
      case 'Unit': T = Unit; break;
      case 'Var': {
        const local = env.get(t.name);
        if (local) { T = local; break; }
        const s = globals.get(t.name);
        if (!s) throw new InferError(s === null ? `${t.name} has no type: its definition has an error` : `${t.name} is not defined`);
        const S = new Map(s.vars.map((x) => [x, fresh(path, `a fresh copy of ${x} in the type of ${t.name}, ${printScheme(s)}`)]));
        T = substSim(S, s.type);
        break;
      }
      case 'Lam': {
        const A = t.ann ? ann(t.ann, path) : fresh(path, `the type of the parameter ${t.param}`);
        T = arrow(A, go(t.body, new Map(env).set(t.param, A), at(0)));
        break;
      }
      case 'App': {
        const F = go(t.fn, env, at(0)), A = go(t.arg, env, at(1));
        T = fresh(path, `the result of ${short(t)}`);
        eq(F, arrow(A, T), path, 'T-App', `${short(t.fn, 16)} is a function that takes ${short(t.arg, 16)}`);
        break;
      }
      case 'If': {
        const C = go(t.cond, env, at(0)), A = go(t.then, env, at(1)), B = go(t.else, env, at(2));
        eq(C, Bool, path, 'T-If', 'the condition is a boolean');
        eq(A, B, path, 'T-If', 'both branches have the same type');
        T = A;
        break;
      }
      case 'Succ': case 'Pred': case 'IsZero': {
        if (numeralValue(t) !== null) { T = Nat; break; } // a numeral: no equation to write
        const kw = t.tag === 'Succ' ? 'succ' : t.tag === 'Pred' ? 'pred' : 'iszero';
        eq(go(t.arg, env, at(0)), Nat, path, `T-${t.tag}`, `the argument of ${kw} is a number`);
        T = t.tag === 'IsZero' ? Bool : Nat;
        break;
      }
      case 'Pair': T = prod(go(t.fst, env, at(0)), go(t.snd, env, at(1))); break;
      case 'Fst': case 'Snd': {
        const P = go(t.arg, env, at(0));
        const A = fresh(path, `the left side of the pair in ${short(t)}`), B = fresh(path, `the right side of the pair in ${short(t)}`);
        eq(P, prod(A, B), path, t.tag === 'Fst' ? 'T-Proj1' : 'T-Proj2', `the argument of ${t.tag.toLowerCase()} is a pair`);
        T = t.tag === 'Fst' ? A : B;
        break;
      }
      case 'Inl': case 'Inr': {
        const A = go(t.arg, env, at(0));
        const other = fresh(path, `the other side of the sum in ${short(t)}`);
        T = t.tag === 'Inl' ? sum(A, other) : sum(other, A);
        if (t.ann) eq(T, ann(t.ann, path), path, t.tag === 'Inl' ? 'T-Inl' : 'T-Inr', 'the annotation');
        break;
      }
      case 'Case': {
        const S = go(t.scrut, env, at(0));
        const A = fresh(path, `the type of ${t.lx}, the left side of the sum`), B = fresh(path, `the type of ${t.rx}, the right side of the sum`);
        eq(S, sum(A, B), path, 'T-Case', 'case analyses a value of a sum type');
        const L = go(t.left, new Map(env).set(t.lx, A), at(1)), R = go(t.right, new Map(env).set(t.rx, B), at(2));
        eq(L, R, path, 'T-Case', 'both branches have the same type');
        T = L;
        break;
      }
      case 'Let': {
        out.hasLet = true;
        const V = go(t.value, env, at(0));
        T = go(t.body, new Map(env).set(t.name, V), at(1));
        break;
      }
      case 'Fix': {
        const F = go(t.arg, env, at(0));
        T = fresh(path, `the type of the fixed point ${short(t)}`);
        eq(F, arrow(T, T), path, 'T-Fix', 'fix takes a function from a type to itself');
        break;
      }
      default:
        throw new InferError(`type inference doesn't handle this construct (${t.tag})`);
    }
    out.types.push({ path, type: T });
    return T;
  };
  try {
    out.type = go(t, new Map(), []);
  } catch (e) {
    if (!(e instanceof InferError)) throw e;
    out.error = e.message;
  }
  out.types.sort((a, b) => cmpPath(a.path, b.path));
  return out;
}

class InferError extends Error {}

const cmpPath = (a: Path, b: Path) => {
  for (let i = 0; i < Math.min(a.length, b.length); i++) if (a[i] !== b[i]) return a[i] - b[i];
  return a.length - b.length;
};

// ---------- phase 2: unification, one rule at a time ----------

export type UnifyRule = 'Delete' | 'Decompose' | 'Orient' | 'Eliminate' | 'Clash' | 'Occurs';

export interface UnifyStep {
  rule: UnifyRule;
  /** The equation this step looks at: the first of `pending`. */
  eq: Constraint;
  /** The equations still to solve before this step, `eq` first. */
  pending: Constraint[];
  /** The substitution found before this step. */
  subst: [string, Type][];
  /** What the step does, in words. */
  message: string;
}

export interface Solution {
  steps: UnifyStep[];
  /** The final substitution (when solved) or the one reached at the failure. */
  subst: [string, Type][];
  ok: boolean;
  /** The equation that can't be solved. */
  failed?: Constraint;
}

const CON: Partial<Record<Type['tag'], string>> = { Arrow: 'arrow', Prod: 'product', Sum: 'sum' };

/**
 * Robinson's unification as rewriting a list of equations (Martelli and Montanari's rules):
 *   Delete     T = T                       drop it
 *   Decompose  A → B = C → D               replace it by A = C and B = D (also × and +)
 *   Orient     T = α (T not a variable)    turn it into α = T
 *   Eliminate  α = T (α not in T)          record α ↦ T, and replace α by T everywhere
 *   Clash      Nat = Bool, Nat = A → B, …  fail: no type has both forms
 *   Occurs     α = T (α in T, T ≠ α)       fail: α would be an infinite type
 */
export function solve(constraints: Constraint[]): Solution {
  let pending = constraints.slice();
  let subst: [string, Type][] = [];
  const steps: UnifyStep[] = [];
  const show = printType;
  while (pending.length) {
    const eq = pending[0], { left: L, right: R } = eq, rest = pending.slice(1);
    const step = (rule: UnifyRule, message: string) => steps.push({ rule, eq, pending, subst, message });
    if (typeEq(L, R)) {
      step('Delete', 'Both sides are the same type: the equation holds, drop it.');
      pending = rest;
    } else if (L.tag !== 'Var' && R.tag === 'Var') {
      step('Orient', `Turn it around, to put the variable ${R.name} on the left.`);
      pending = [{ ...eq, left: R, right: L }, ...rest];
    } else if (L.tag === 'Var') {
      if (occurs(L.name, R)) {
        step('Occurs', `${L.name} appears inside ${show(R)}. A solution would be an infinite type ${L.name} = ${show(substOnce(L.name, R, R))} = ⋯. No type is equal to a part of itself: there is no solution.`);
        return { steps, subst, ok: false, failed: eq };
      }
      const one = new Map([[L.name, R]]);
      const sub = (c: Constraint): Constraint => ({ ...c, left: applySubst(one, c.left), right: applySubst(one, c.right) });
      step('Eliminate', `Solve for ${L.name}: replace ${L.name} by ${show(R)} in the other equations and in the solution so far.`);
      subst = [...subst.map(([x, T]): [string, Type] => [x, applySubst(one, T)]), [L.name, R]];
      pending = rest.map(sub);
    } else if (L.tag === R.tag && (L.tag === 'Arrow' || L.tag === 'Prod' || L.tag === 'Sum')) {
      const parts: [Type, Type][] = L.tag === 'Arrow'
        ? [[L.from, (R as typeof L).from], [L.to, (R as typeof L).to]]
        : [[(L as { left: Type }).left, (R as { left: Type }).left], [(L as { right: Type }).right, (R as { right: Type }).right]];
      const what = L.tag === 'Arrow' ? 'their argument types are equal and their result types are equal' : 'their left sides are equal and their right sides are equal';
      step('Decompose', `Two ${CON[L.tag]} types are equal when ${what}: replace the equation by two smaller ones.`);
      pending = [...parts.map(([left, right]) => ({ ...eq, left, right })), ...rest];
    } else {
      const both = isBase(L) && isBase(R) ? `${show(L)} and ${show(R)} are different base types` : `${show(L)} and ${show(R)} have different shapes (${describe(L)} and ${describe(R)})`;
      step('Clash', `${both}: no type is both. There is no solution.`);
      return { steps, subst, ok: false, failed: eq };
    }
  }
  return { steps, subst, ok: true };
}

const isBase = (T: Type) => T.tag === 'Bool' || T.tag === 'Nat' || T.tag === 'Unit';
const describe = (T: Type) => T.tag === 'Arrow' ? 'a function type' : T.tag === 'Prod' ? 'a product' : T.tag === 'Sum' ? 'a sum' : `the base type ${T.tag}`;

/** The solved type of the term: the substitution applied to it. */
export function solvedType(c: Constraints, s: Solution): Type | null {
  if (!c.type || !s.ok) return null;
  return applySubst(new Map(s.subst), c.type);
}

// ---------- algorithm W, with let-polymorphism ----------

type Show = (T: Type) => string;

/** A derivation under construction: types contain unknowns, texts are computed at the end. */
interface Raw {
  rule: string;
  env: Env;
  term: Term;
  type: Type | null;
  premises: Raw[];
  error?: (show: Show) => string;
  side?: (show: Show, scheme: (s: Scheme) => string) => string;
}

/** A local variable: bound by λ or case (a type) or by let (a scheme). */
type Env = readonly { name: string; scheme: Scheme }[];

type Failure = { kind: 'clash' | 'occurs'; a: Type; b: Type };

class W {
  private n = 0;
  readonly S = new Map<string, Type>();
  private named = new Map<string, Type>();
  constructor(private globals: ReadonlyMap<string, Scheme | null>) {}

  fresh(): Type { return tvar(`?${this.n++}`); }
  resolve(T: Type): Type { return applySubst(this.S, T); }

  /** Unify, extending S; on failure, S may be partly extended, and the innermost clash is reported. */
  unify(a: Type, b: Type): Failure | null {
    a = this.resolve(a); b = this.resolve(b);
    if (a.tag === 'Var' && b.tag === 'Var' && a.name === b.name) return null;
    if (b.tag === 'Var' && a.tag !== 'Var') [a, b] = [b, a];
    if (a.tag === 'Var') {
      if (occurs(a.name, b)) return { kind: 'occurs', a, b };
      this.S.set(a.name, b);
      return null;
    }
    if (a.tag !== b.tag) return { kind: 'clash', a, b };
    switch (a.tag) {
      case 'Arrow': return this.unify(a.from, (b as typeof a).from) ?? this.unify(a.to, (b as typeof a).to);
      case 'Prod': case 'Sum': return this.unify(a.left, (b as typeof a).left) ?? this.unify(a.right, (b as typeof a).right);
      default: return typeEq(a, b) ? null : { kind: 'clash', a, b };
    }
  }

  ann(T: Type): Type {
    const S = new Map<string, Type>();
    for (const x of ftv(T)) {
      if (!this.named.has(x)) this.named.set(x, this.fresh());
      S.set(x, this.named.get(x)!);
    }
    return substSim(S, T);
  }

  generalize(env: Env, T: Type): Scheme {
    T = this.resolve(T);
    const inEnv = new Set<string>();
    for (const e of env) {
      const U = this.resolve(e.scheme.type);
      for (const x of ftv(U)) if (!e.scheme.vars.includes(x)) inEnv.add(x);
    }
    return { vars: ftv(T).filter((x) => !inEnv.has(x)), type: T };
  }

  infer(t: Term, env: Env): Raw {
    const node = (rule: string, type: Type | null, premises: Raw[] = [], extra: Partial<Raw> = {}): Raw => ({ rule, env, term: t, type, premises, ...extra });
    const fail = (rule: string, premises: Raw[], error: (show: Show) => string) => node(rule, null, premises, { error });
    const why = (f: Failure, show: Show, outer?: [Type, Type]) => {
      if (f.kind === 'occurs') return ` (${show(f.a)} would be an infinite type: ${show(f.a)} = ${show(f.b)})`;
      if (outer && show(f.a) === show(outer[0]) && show(f.b) === show(outer[1])) return '';
      if (outer && show(f.b) === show(outer[0]) && show(f.a) === show(outer[1])) return '';
      return ` (${show(f.a)} ≠ ${show(f.b)})`;
    };
    switch (t.tag) {
      case 'True': return node('T-True', Bool);
      case 'False': return node('T-False', Bool);
      case 'Zero': return node('T-Zero', Nat);
      case 'Unit': return node('T-Unit', Unit);

      case 'Var': {
        for (let i = env.length - 1; i >= 0; i--) {
          if (env[i].name === t.name) return this.instantiate(node, env[i].scheme, t.name, true);
        }
        const s = this.globals.get(t.name);
        if (s === null) return fail('T-Var', [], () => `${t.name} has no type: its definition has an error`);
        if (!s) return fail('T-Var', [], () => `${t.name} is not in the context`);
        return this.instantiate(node, s, t.name, false);
      }

      case 'Lam': {
        const A = t.ann ? this.ann(t.ann) : this.fresh();
        const p = this.infer(t.body, [...env, { name: t.param, scheme: { vars: [], type: A } }]);
        return node('T-Abs', p.type && arrow(A, p.type), [p]);
      }

      case 'App': {
        const p1 = this.infer(t.fn, env);
        if (!p1.type) return node('T-App', null, [p1]);
        const p2 = this.infer(t.arg, env);
        if (!p2.type) return node('T-App', null, [p1, p2]);
        const F = p1.type, A = p2.type, B = this.fresh();
        const r = this.resolve(F);
        if (r.tag !== 'Var' && r.tag !== 'Arrow') return fail('T-App', [p1, p2], (show) => `this applies something of type ${show(F)}, which is not a function`);
        const f = this.unify(F, arrow(A, B));
        if (f) {
          return fail('T-App', [p1, p2], (show) => r.tag === 'Arrow'
            ? `the function expects an argument of type ${show(r.from)}, but the argument has type ${show(A)}${why(f, show, [r.from, A])}`
            : `the function has type ${show(F)} and is applied to an argument of type ${show(A)}${why(f, show)}`);
        }
        return node('T-App', B, [p1, p2]);
      }

      case 'If': {
        const ps: Raw[] = [];
        for (const s of [t.cond, t.then, t.else]) {
          const p = this.infer(s, env);
          ps.push(p);
          if (!p.type) return node('T-If', null, ps);
        }
        const [C, A, B] = ps.map((p) => p.type!);
        const f1 = this.unify(C, Bool);
        if (f1) return fail('T-If', ps, (show) => `the condition has type ${show(C)}, but must be Bool${why(f1, show, [C, Bool])}`);
        const f2 = this.unify(A, B);
        if (f2) return fail('T-If', ps, (show) => `the two branches must have the same type, but one is ${show(A)} and the other ${show(B)}${why(f2, show, [A, B])}`);
        return node('T-If', A, ps);
      }

      case 'Succ': case 'Pred': case 'IsZero': {
        const rule = `T-${t.tag}`, kw = t.tag === 'Succ' ? 'succ' : t.tag === 'Pred' ? 'pred' : 'iszero';
        const p = this.infer(t.arg, env);
        if (!p.type) return node(rule, null, [p]);
        const f = this.unify(p.type, Nat);
        if (f) return fail(rule, [p], (show) => `the argument of ${kw} has type ${show(p.type!)}, but must be Nat${why(f, show, [p.type!, Nat])}`);
        return node(rule, t.tag === 'IsZero' ? Bool : Nat, [p]);
      }

      case 'Pair': {
        const p1 = this.infer(t.fst, env);
        if (!p1.type) return node('T-Pair', null, [p1]);
        const p2 = this.infer(t.snd, env);
        return node('T-Pair', p2.type && prod(p1.type, p2.type), [p1, p2]);
      }

      case 'Fst': case 'Snd': {
        const rule = t.tag === 'Fst' ? 'T-Proj1' : 'T-Proj2';
        const p = this.infer(t.arg, env);
        if (!p.type) return node(rule, null, [p]);
        const A = this.fresh(), B = this.fresh();
        const f = this.unify(p.type, prod(A, B));
        if (f) return fail(rule, [p], (show) => `${t.tag.toLowerCase()} needs a pair, but its argument has type ${show(p.type!)}`);
        return node(rule, t.tag === 'Fst' ? A : B, [p]);
      }

      case 'Inl': case 'Inr': {
        const rule = t.tag === 'Inl' ? 'T-Inl' : 'T-Inr';
        const p = this.infer(t.arg, env);
        if (!p.type) return node(rule, null, [p]);
        const other = this.fresh();
        const T = t.tag === 'Inl' ? sum(p.type, other) : sum(other, p.type);
        if (t.ann) {
          const U = this.ann(t.ann);
          const f = this.unify(T, U);
          if (f) return fail(rule, [p], (show) => `${t.tag.toLowerCase()} of a ${show(p.type!)}, but the annotation says ${show(U)}${why(f, show)}`);
        }
        return node(rule, T, [p]);
      }

      case 'Case': {
        const p0 = this.infer(t.scrut, env);
        if (!p0.type) return node('T-Case', null, [p0]);
        const A = this.fresh(), B = this.fresh();
        const f0 = this.unify(p0.type, sum(A, B));
        if (f0) return fail('T-Case', [p0], (show) => `case needs a value of a sum type, but this one has type ${show(p0.type!)}`);
        const p1 = this.infer(t.left, [...env, { name: t.lx, scheme: { vars: [], type: A } }]);
        if (!p1.type) return node('T-Case', null, [p0, p1]);
        const p2 = this.infer(t.right, [...env, { name: t.rx, scheme: { vars: [], type: B } }]);
        if (!p2.type) return node('T-Case', null, [p0, p1, p2]);
        const L = p1.type, R = p2.type;
        const f = this.unify(L, R);
        if (f) return fail('T-Case', [p0, p1, p2], (show) => `the two branches must have the same type, but one is ${show(L)} and the other ${show(R)}${why(f, show, [L, R])}`);
        return node('T-Case', L, [p0, p1, p2]);
      }

      case 'Let': {
        const p1 = this.infer(t.value, env);
        if (!p1.type) return node('T-Let', null, [p1]);
        const s = this.generalize(env, p1.type);
        const p2 = this.infer(t.body, [...env, { name: t.name, scheme: s }]);
        return node('T-Let', p2.type, [p1, p2]);
      }

      case 'Fix': {
        const p = this.infer(t.arg, env);
        if (!p.type) return node('T-Fix', null, [p]);
        const A = this.fresh();
        const f = this.unify(p.type, arrow(A, A));
        if (f) return fail('T-Fix', [p], (show) => `fix needs a function from a type to itself, T → T, but its argument has type ${show(p.type!)}${why(f, show)}`);
        return node('T-Fix', A, [p]);
      }

      default:
        return fail('?', [], () => `type inference doesn't handle this construct (${t.tag})`);
    }
  }

  /** T-Var: a fresh copy of the variable's scheme. */
  private instantiate(node: (rule: string, type: Type | null, premises?: Raw[], extra?: Partial<Raw>) => Raw, s: Scheme, x: string, local: boolean): Raw {
    const copies = s.vars.map((a) => [a, this.fresh()] as const);
    const T = substSim(new Map(copies), s.type);
    return node('T-Var', T, [], {
      side: (show, scheme) => {
        if (!s.vars.length) return `${x}:${show(s.type)} ${local ? '∈ Γ' : 'is defined above'}`;
        // the scheme's own variables are bound: show them with their names in the scheme
        return `${x} : ${scheme(s)}, with ${copies.map(([a, b]) => `${local ? show(tvar(a)) : a} := ${show(b)}`).join(', ')}`;
      },
    });
  }
}

/** Turn a raw derivation into a Derivation, with unknowns solved and renamed α, β, … in order. */
function finish(w: W, root: Raw): { derivation: Derivation; rename: Map<string, string> } {
  const rename = new Map<string, string>();
  const see = (T: Type) => { for (const x of ftv(w.resolve(T))) if (!rename.has(x)) rename.set(x, greek(rename.size)); };
  const visit = (r: Raw) => {
    if (r.type) see(r.type);
    for (const p of r.premises) visit(p);
  };
  if (root.type) see(root.type);
  visit(root);
  const show: Show = (T) => {
    const U = w.resolve(T);
    for (const x of ftv(U)) if (!rename.has(x)) rename.set(x, greek(rename.size));
    return printType(renameType(U, rename));
  };
  const scheme = (s: Scheme) => {
    // Bound variables of a local scheme are internal unknowns: name them like the others.
    const U = w.resolve(s.type);
    const vars = ftv(U).filter((x) => s.vars.includes(x));
    if (vars.some((x) => x.startsWith('?'))) {
      return (vars.length ? `∀${vars.map((x) => show(tvar(x))).join(' ')}. ` : '') + show(U);
    }
    return printScheme(s);
  };
  const ctxText = (env: Env) => env.map((e) => `${e.name}:${e.scheme.vars.length ? scheme(e.scheme) : show(e.scheme.type)}`).join(', ');
  const go = (r: Raw): Derivation => ({
    rule: r.rule,
    ctx: [],
    ctxText: ctxText(r.env),
    term: r.term,
    type: r.type && renameType(w.resolve(r.type), rename),
    premises: r.premises.map(go),
    ...(r.error ? { error: r.error(show) } : {}),
    ...(r.side ? { side: r.side(show, scheme) } : {}),
  });
  return { derivation: go(root), rename };
}

export interface InferResult {
  derivation: Derivation;
  /** The principal type, with variables named α, β, … */
  type: Type | null;
  /** The principal type scheme: every variable generalized. */
  scheme: Scheme | null;
}

/** Algorithm W on a closed term (definitions above it are in `globals`). */
export function inferTerm(t: Term, globals: ReadonlyMap<string, Scheme | null> = new Map()): InferResult {
  const w = new W(globals);
  const raw = w.infer(t, []);
  const { derivation } = finish(w, raw);
  const type = derivation.type;
  return { derivation, type, scheme: type && { vars: ftv(type), type } };
}

export interface MLItem extends ItemResult {
  scheme: Scheme | null;
}

/** Infer the type scheme of every item of a program, in order. Each definition is generalized. */
export function inferProgram(prog: Program): MLItem[] {
  const globals = new Map<string, Scheme | null>();
  const out: MLItem[] = [];
  for (const d of prog.defs) {
    const r = inferTerm(d.term, globals);
    globals.set(d.name, r.scheme);
    out.push({ name: d.name, line: d.line, derivation: r.derivation, type: r.type, scheme: r.scheme });
  }
  if (prog.main) {
    const r = inferTerm(prog.main.term, globals);
    out.push({ name: null, line: prog.main.line, derivation: r.derivation, type: r.type, scheme: r.scheme });
  }
  return out;
}

/** The schemes of a program's definitions, for `generate`. */
export function globalSchemes(items: MLItem[]): Map<string, Scheme | null> {
  return new Map(items.filter((it) => it.name !== null).map((it) => [it.name!, it.scheme]));
}
