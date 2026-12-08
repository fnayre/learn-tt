// Type operators and kinds (chapter 12): System Fω.
//
// Types now contain functions from types to types, λX::K. T, and their applications F T.
// - Kinding: Γ ⊢ T :: K, as a derivation tree. Kinds are to types what simple types are to
//   terms: the kinding rules are the rules of the STLC, one level up.
// - Type equivalence: two types are equivalent when they have the same normal form, after
//   unfolding definitions (δ) and β-reducing type operators applied to arguments. Because
//   kinds are simple types, every well-kinded type has a normal form (chapter 5), so the
//   type checker can decide equivalence by normalizing.
// - `typeSteps`: normalization one step at a time, leftmost-outermost first.

import type { Program } from './parser';
import { printKind, printType, typeChildren } from './print';
import { type Kind, type Type, STAR, ftvType, karrow, kindEq, substTy, typeEq } from './syntax';

/** The kinds of the type variables in scope. */
export type KCtx = readonly (readonly [string, Kind])[];

export interface KDerivation {
  /** K-TVar, K-Abs, K-App, K-Arrow, K-All, … */
  rule: string;
  ctx: KCtx;
  type: Type;
  /** null when this node, or one of its premises, failed. */
  kind: Kind | null;
  premises: KDerivation[];
  error?: string;
  side?: string;
}

/** A type definition `type Name = T` of the program, with its kind. */
export interface TypeDef {
  name: string;
  /** The definition, with its parameters as λs: type Pair A B = T is Pair = λA B. T. */
  type: Type;
  line: number;
  /** null if the definition is ill-kinded. */
  kind: Kind | null;
  derivation: KDerivation;
}
export type TypeDefs = ReadonlyMap<string, TypeDef>;

const show = (T: Type) => printType(T);
const pk = (K: Kind) => printKind(K);

/** How many arguments a type operator of kind K takes before it is a type of kind *. */
export const arity = (K: Kind): number => K.tag === 'Star' ? 0 : 1 + arity(K.to);

/** The derivation of Γ ⊢ T :: K. */
export function kinding(T: Type, ctx: KCtx = [], defs: TypeDefs = new Map()): KDerivation {
  const go = (T: Type, ctx: KCtx): KDerivation => {
    const node = (rule: string, kind: Kind | null, premises: KDerivation[] = [], extra: Partial<KDerivation> = {}): KDerivation =>
      ({ rule, ctx, type: T, kind, premises, ...extra });
    const fail = (rule: string, error: string, premises: KDerivation[] = []) => node(rule, null, premises, { error });
    /** The parts of →, ×, +, records, ∀ and ∃ must be types of values. */
    const proper = (rule: string, what: string, parts: Type[], ctxs: KCtx[] = parts.map(() => ctx)) => {
      const ps = parts.map((p, i) => go(p, ctxs[i]));
      if (ps.some((p) => !p.kind)) return node(rule, null, ps);
      const bad = ps.find((p) => p.kind!.tag !== 'Star');
      if (bad) return fail(rule, `${what} must be a type of kind *, but ${show(bad.type)} has kind ${pk(bad.kind!)}: ${operatorHint(bad.type, bad.kind!)}`, ps);
      return node(rule, STAR, ps);
    };
    switch (T.tag) {
      case 'Bool': case 'Nat': case 'Unit': case 'Empty': return node('K-Base', STAR);
      case 'Var': {
        for (let i = ctx.length - 1; i >= 0; i--) {
          if (ctx[i][0] === T.name) return node('K-TVar', ctx[i][1], [], { side: `${T.name} :: ${pk(ctx[i][1])} ∈ Γ` });
        }
        return fail('K-TVar', `the type variable ${T.name} is not in scope: bind it with ΛX. …, ∀X. …, ∃X. … or λX. …`);
      }
      case 'Alias': {
        const d = defs.get(T.name);
        if (!d) return fail('K-Def', `the type ${T.name} is not defined`);
        if (!d.kind) return fail('K-Def', `${T.name} has no kind: its definition has an error`);
        return node('K-Def', d.kind, [], { side: `${T.name} :: ${pk(d.kind)} is defined above` });
      }
      case 'Arrow': return proper('K-Arrow', 'each side of →', [T.from, T.to]);
      case 'Prod': return proper('K-Prod', 'each side of ×', [T.left, T.right]);
      case 'Sum': return proper('K-Sum', 'each side of +', [T.left, T.right]);
      case 'Record': return proper('K-Rcd', 'each field of a record', T.fields.map((f) => f.type));
      case 'Forall': case 'Exists':
        return proper(T.tag === 'Forall' ? 'K-All' : 'K-Some', `the body of ${T.tag === 'Forall' ? '∀' : '∃'}`, [T.body], [[...ctx, [T.name, T.kind ?? STAR]]]);
      case 'TyLam': {
        const p = go(T.body, [...ctx, [T.name, T.kind]]);
        return node('K-Abs', p.kind && karrow(T.kind, p.kind), [p]);
      }
      case 'TyApp': {
        const ps = [go(T.fn, ctx), go(T.arg, ctx)];
        const [f, a] = ps.map((p) => p.kind);
        if (!f) return node('K-App', null, ps);
        if (f.tag === 'Star') return fail('K-App', `${show(T.fn)} has kind *: it is a type, not a type operator, so it can't be applied to ${show(T.arg)}`, ps);
        if (!a) return node('K-App', null, ps);
        if (!kindEq(f.from, a)) return fail('K-App', `${show(T.fn)} expects a type of kind ${pk(f.from)}, but ${show(T.arg)} has kind ${pk(a)}`, ps);
        return node('K-App', f.to, ps);
      }
      case 'Kind': return fail('K-Base', 'a kind is not a type');
      case 'Top': return node('K-Top', STAR);
      case 'Ref': return proper('K-Ref', 'the contents of a reference', [T.arg]);
      case 'Mu': return proper('K-Mu', 'the body of μ', [T.body], [[...ctx, [T.name, STAR]]]);
      case 'Dyn': return node('K-Dyn', STAR);
    }
  };
  return go(T, ctx);
}

/** Why a type operator is not a type: it's missing its arguments. */
export function operatorHint(T: Type, K: Kind): string {
  const n = arity(K);
  return `it is a type operator, not a type: apply it to ${n === 1 ? 'a type' : `${n} types`}, like ${show(T)} ${['Nat', 'Bool', 'Unit'].slice(0, n).join(' ') || '…'}`;
}

export function firstKindError(d: KDerivation): KDerivation | null {
  for (const p of d.premises) {
    const e = firstKindError(p);
    if (e) return e;
  }
  return d.error ? d : null;
}

/** Kind-check the program's type definitions, in order: each may use the ones above it. */
export function checkTypeDefs(prog: Program): TypeDef[] {
  const defs = new Map<string, TypeDef>();
  for (const t of prog.types ?? []) {
    const derivation = kinding(t.type, [], defs);
    const def: TypeDef = { name: t.name, type: t.type, line: t.line, kind: derivation.kind, derivation };
    defs.set(t.name, def);
  }
  return [...defs.values()];
}

export const defsMap = (defs: readonly TypeDef[]): TypeDefs => new Map(defs.map((d) => [d.name, d]));

// ---------- normalization and equivalence ----------

/** Normalizing a type takes too many steps (only for ill-kinded types, or huge ones). */
export class TypeLoop extends Error {}

const FUEL = 5000;

/**
 * Weak head normal form: unfold definitions and β-reduce at the head, until the type is
 * a →, ×, ∀, … or a type variable applied to arguments. That's enough to see what a type is.
 */
export function whnf(T: Type, defs: TypeDefs, fuel = { n: FUEL }): Type {
  for (;;) {
    if (--fuel.n < 0) throw new TypeLoop('this type takes too long to normalize');
    if (T.tag === 'Alias') {
      const d = defs.get(T.name);
      if (!d) return T;
      T = d.type;
    } else if (T.tag === 'TyApp') {
      const f = whnf(T.fn, defs, fuel);
      if (f.tag !== 'TyLam') return f === T.fn ? T : { tag: 'TyApp', fn: f, arg: T.arg };
      T = substTy(f.body, f.name, T.arg);
    } else return T;
  }
}

/** The normal form of a type: no definitions left, and no β-redex (λX. T) U anywhere. */
export function normalize(T: Type, defs: TypeDefs, fuel = { n: FUEL }): Type {
  const go = (T: Type): Type => {
    T = whnf(T, defs, fuel);
    switch (T.tag) {
      case 'Arrow': return { tag: 'Arrow', from: go(T.from), to: go(T.to) };
      case 'Prod': case 'Sum': return { tag: T.tag, left: go(T.left), right: go(T.right) };
      case 'Record': return { tag: 'Record', fields: T.fields.map((f) => ({ label: f.label, type: go(f.type) })) };
      case 'Forall': case 'Exists': case 'TyLam': return { ...T, body: go(T.body) };
      case 'TyApp': return { tag: 'TyApp', fn: go(T.fn), arg: go(T.arg) };
      default: return T;
    }
  };
  return go(T);
}

/** β-reduce, but leave definitions folded: (λA. A × A) Nat becomes Nat × Nat, List Nat stays List Nat. */
export function betaNormal(T: Type, fuel = { n: FUEL }): Type {
  const go = (T: Type): Type => {
    if (--fuel.n < 0) throw new TypeLoop('this type takes too long to normalize');
    switch (T.tag) {
      case 'TyApp': {
        const f = go(T.fn), a = go(T.arg);
        return f.tag === 'TyLam' ? go(substTy(f.body, f.name, a)) : { tag: 'TyApp', fn: f, arg: a };
      }
      case 'Arrow': return { tag: 'Arrow', from: go(T.from), to: go(T.to) };
      case 'Prod': case 'Sum': return { tag: T.tag, left: go(T.left), right: go(T.right) };
      case 'Record': return { tag: 'Record', fields: T.fields.map((f) => ({ label: f.label, type: go(f.type) })) };
      case 'Forall': case 'Exists': case 'TyLam': return { ...T, body: go(T.body) };
      default: return T;
    }
  };
  return go(T);
}

/** S ≡ T: the same normal form, up to the names of bound variables. */
export function equiv(S: Type, T: Type, defs: TypeDefs): boolean {
  if (typeEq(S, T)) return true;
  try {
    return typeEq(normalize(S, defs), normalize(T, defs));
  } catch (e) {
    if (e instanceof TypeLoop) return false;
    throw e;
  }
}

/** The free type variables of a type, once its definitions are unfolded and its redexes reduced. */
export function ftvNormal(T: Type, defs: TypeDefs): Set<string> {
  try { return ftvType(normalize(T, defs)); } catch { return ftvType(T); }
}

// ---------- one step at a time ----------

export interface TypeStep {
  /** The type before the step. */
  type: Type;
  /** Where the redex is (see `typeChildren`). */
  path: number[];
  /** 'δ' unfolds a definition, 'β' applies a type operator. */
  rule: 'δ' | 'β';
  /** For δ: the name unfolded. */
  unfolded?: string;
  after: Type;
}

function replaceTypeAt(T: Type, path: number[], U: Type): Type {
  if (!path.length) return U;
  const [i, ...rest] = path;
  const kid = (k: Type) => replaceTypeAt(k, rest, U);
  switch (T.tag) {
    case 'Arrow': return i === 0 ? { ...T, from: kid(T.from) } : { ...T, to: kid(T.to) };
    case 'Prod': case 'Sum': return i === 0 ? { ...T, left: kid(T.left) } : { ...T, right: kid(T.right) };
    case 'Record': return { tag: 'Record', fields: T.fields.map((f, j) => j === i ? { label: f.label, type: kid(f.type) } : f) };
    case 'Forall': case 'Exists': case 'TyLam': return { ...T, body: kid(T.body) };
    case 'TyApp': return i === 0 ? { ...T, fn: kid(T.fn) } : { ...T, arg: kid(T.arg) };
    default: return T;
  }
}

/** The leftmost-outermost redex of T, reduced; null if T is in normal form. */
export function typeStep(T: Type, defs: TypeDefs): TypeStep | null {
  const find = (U: Type, path: number[]): Omit<TypeStep, 'type' | 'after'> & { reduct: Type } | null => {
    if (U.tag === 'Alias' && defs.has(U.name)) return { path, rule: 'δ', unfolded: U.name, reduct: defs.get(U.name)!.type };
    if (U.tag === 'TyApp' && U.fn.tag === 'TyLam') return { path, rule: 'β', reduct: substTy(U.fn.body, U.fn.name, U.arg) };
    for (const [i, k] of typeChildren(U).entries()) {
      const r = find(k, [...path, i]);
      if (r) return r;
    }
    return null;
  };
  const r = find(T, []);
  if (!r) return null;
  return { type: T, path: r.path, rule: r.rule, unfolded: r.unfolded, after: replaceTypeAt(T, r.path, r.reduct) };
}

/** Every step from T to its normal form (at most `limit`). */
export function typeSteps(T: Type, defs: TypeDefs, limit = 200): { steps: TypeStep[]; normal: Type; complete: boolean } {
  const steps: TypeStep[] = [];
  for (let s = typeStep(T, defs); s && steps.length < limit; s = typeStep(T, defs)) {
    steps.push(s);
    T = s.after;
  }
  return { steps, normal: T, complete: steps.length < limit || !typeStep(T, defs) };
}

// ---------- folding definitions back, for display ----------

/** The parameters and body of a definition: type Pair A B = T has parameters A, B. */
function paramsOf(T: Type): { params: string[]; body: Type } {
  const params: string[] = [];
  while (T.tag === 'TyLam') { params.push(T.name); T = T.body; }
  return { params, body: T };
}

/** Can T be written as the definition `def` applied to arguments? First-order matching, up to bound names. */
function matchDef(def: TypeDef, T: Type): Type[] | null {
  const { params, body } = paramsOf(def.type);
  const sub = new Map<string, Type>();
  const go = (P: Type, T: Type, ep: Map<string, number>, et: Map<string, number>, depth: number): boolean => {
    if (P.tag === 'Var' && !ep.has(P.name) && params.includes(P.name)) {
      // a parameter: it can't capture a variable bound inside the part being matched
      for (const x of ftvType(T)) if (et.has(x)) return false;
      const had = sub.get(P.name);
      if (had) return typeEq(had, T);
      sub.set(P.name, T);
      return true;
    }
    switch (P.tag) {
      case 'Var': {
        if (T.tag !== 'Var') return false;
        const i = ep.get(P.name), j = et.get(T.name);
        return i === undefined && j === undefined ? P.name === T.name : i === j;
      }
      case 'Forall': case 'Exists': case 'TyLam': {
        if (T.tag !== P.tag || !kindEq(P.kind, (T as typeof P).kind)) return false;
        return go(P.body, (T as typeof P).body, new Map(ep).set(P.name, depth), new Map(et).set((T as typeof P).name, depth), depth + 1);
      }
      case 'Arrow': return T.tag === 'Arrow' && go(P.from, T.from, ep, et, depth) && go(P.to, T.to, ep, et, depth);
      case 'Prod': case 'Sum': return T.tag === P.tag && go(P.left, T.left, ep, et, depth) && go(P.right, T.right, ep, et, depth);
      case 'TyApp': return T.tag === 'TyApp' && go(P.fn, T.fn, ep, et, depth) && go(P.arg, T.arg, ep, et, depth);
      case 'Record': return T.tag === 'Record' && P.fields.length === T.fields.length &&
        P.fields.every((f, i) => f.label === T.fields[i].label && go(f.type, T.fields[i].type, ep, et, depth));
      case 'Alias': return T.tag === 'Alias' && T.name === P.name;
      default: return T.tag === P.tag;
    }
  };
  if (!go(body, T, new Map(), new Map(), 0) || params.some((x) => !sub.has(x))) return null;
  return params.map((x) => sub.get(x)!);
}

/** A definition worth folding back: not a variable or a variable applied to arguments (it would match too much). */
function foldable(def: TypeDef): boolean {
  if (!def.kind) return false;
  let { body } = paramsOf(def.type);
  while (body.tag === 'TyApp') body = body.fn;
  return body.tag !== 'Var' && body.tag !== 'TyLam';
}

/**
 * Write T with the program's definitions where possible: ∀R. (Nat → R → R) → R → R
 * becomes List Nat. The parts are folded first, then the whole.
 */
export function foldDefs(T: Type, defs: readonly TypeDef[]): Type {
  const usable = defs.filter(foldable);
  if (!usable.length) return T;
  const go = (T: Type): Type => {
    let U: Type;
    switch (T.tag) {
      case 'Arrow': U = { tag: 'Arrow', from: go(T.from), to: go(T.to) }; break;
      case 'Prod': case 'Sum': U = { tag: T.tag, left: go(T.left), right: go(T.right) }; break;
      case 'Record': U = { tag: 'Record', fields: T.fields.map((f) => ({ label: f.label, type: go(f.type) })) }; break;
      case 'Forall': case 'Exists': case 'TyLam': U = { ...T, body: go(T.body) }; break;
      case 'TyApp': U = { tag: 'TyApp', fn: go(T.fn), arg: go(T.arg) }; break;
      default: return T;
    }
    for (const d of usable) {
      const args = matchDef(d, U);
      if (args) return args.reduce<Type>((fn, arg) => ({ tag: 'TyApp', fn, arg }), { tag: 'Alias', name: d.name });
    }
    return U;
  };
  return go(T);
}
