// Chapter 16: λΠ, types that depend on values.
//
// In the languages of the earlier chapters, terms and types are two separate syntaxes. Here
// they are one: a type is a term whose type is `Type`, a type family like `Vec : Nat → Type`
// is a function that returns a type, and the type checker computes with terms to compare types.
//
//   Type                       the sort of types; Type : Kind (Kind can't be written)
//   (x : A) -> B               a Π type: functions whose result type B mentions the argument x
//   A -> B                     the same when x does not occur in B
//   (x : A) * B                a Σ type: pairs whose second component's type mentions the first
//   A * B                      the same when x does not occur in B
//   forall x : A. B            another way to write (x : A) -> B;  exists x : A. B  for (x : A) * B
//   \x. t   \x:A. t   \(x : A) (y : B). t                  functions
//   (t, u)   (t, u, v)   fst t   snd t                    pairs; (t, u, v) is (t, (u, v))
//   Nat  0  1  succ t   natrec n of 0 => z | succ k, r => s    numbers and recursion on them
//   Bool  true  false  if b then t else u                 booleans
//   Unit  unit   Empty  absurd t                          the types with one value and with none
//   (t : T)                                               ascription
//
// A program is a list of items, as in the other levels (an item starts on a line that is not
// indented):
//
//   postulate P : Nat -> Type                 a constant: assumed, with no definition
//   let Vec (n : Nat) : Type = …              a definition, with its parameters and its type
//   let one : Nat = 1                         a definition with a signature
//   let two = succ one                        a definition whose type is synthesized
//   data List (A : Type) : Type where         an inductive type (chapter 20): its constructors,
//     | nil : List A                          and an eliminator elimList, which computes by ι;
//     | cons : A -> List A -> List A          unsafe data skips the positivity check
//   Vec 2                                     the program's result
//
// The checker is a pure type system with natural numbers, booleans, unit, the empty type and Σ,
// parameterized by a corner of the λ-cube (chapter 17): which of the four Π rules (s1, s2) it has.
// By default it is λP (λΠ, LF, chapter 16): a Π may only range over values (its domain has type
// Type), never over types. λC, the Calculus of Constructions, has all four rules; λ* collapses
// Kind into Type (Type : Type). Recursion on numbers and `if` may return types (large
// elimination) and their result type may depend on the number or boolean they look at when it is
// a variable (dependent elimination, chapter 20), in the corners that have types depending on
// terms. Types are compared by computing their normal forms (the conversion rule, T-Conv).

import { ParseError } from './parser';
import { type EqNode, convert } from './nbe';
import { constArity, elimType, iotaStep, motiveType, positivity, spineOf } from './inductive';

export type BaseName = 'Nat' | 'Bool' | 'Unit' | 'Empty';

export type DTerm =
  | { tag: 'Var'; name: string }
  | { tag: 'Sort'; sort: 'Type' | 'Kind' }
  /** (x : dom) → cod; x is bound in cod. A non-dependent arrow binds a variable that does not occur. */
  | { tag: 'Pi'; name: string; dom: DTerm; cod: DTerm }
  /** (x : dom) × cod; x is bound in cod. */
  | { tag: 'Sigma'; name: string; dom: DTerm; cod: DTerm }
  | { tag: 'Lam'; name: string; ann: DTerm | null; body: DTerm }
  | { tag: 'App'; fn: DTerm; arg: DTerm }
  | { tag: 'Pair'; fst: DTerm; snd: DTerm }
  | { tag: 'Fst'; arg: DTerm }
  | { tag: 'Snd'; arg: DTerm }
  | { tag: 'Base'; name: BaseName }
  | { tag: 'Zero' }
  | { tag: 'Succ'; arg: DTerm }
  | { tag: 'True' }
  | { tag: 'False' }
  | { tag: 'UnitV' }
  | { tag: 'If'; cond: DTerm; then: DTerm; else: DTerm }
  /** natrec scrut of 0 => zero | succ k, r => succ: k and r are bound in `succ`. */
  | { tag: 'NatRec'; scrut: DTerm; zero: DTerm; k: string; r: string; succ: DTerm }
  | { tag: 'Absurd'; arg: DTerm }
  | { tag: 'Ann'; term: DTerm; type: DTerm }
  /** A constant declared by a data declaration (chapter 20): the type, a constructor, or the eliminator. */
  | { tag: 'Const'; name: string; info: ConstInfo };

/** A parameter, an index or a field of a data declaration. */
export interface DataField { name: string; type: DTerm }
export interface DataCon {
  name: string;
  line: number;
  /** Its type as written, with the parameters free. */
  type: DTerm;
  /** Its arguments after the parameters (the binders of its type, named). */
  fields: DataField[];
  /** The indices of the type it builds, or null if it doesn't build the declared type with its parameters. */
  result: DTerm[] | null;
}
/** A data declaration (chapter 20). */
export interface DataSig {
  name: string;
  /** The name of the eliminator: elim followed by the name of the type. */
  elim: string;
  line: number;
  /** Declared with `unsafe data`: no positivity check. */
  unsafe: boolean;
  params: DataField[];
  indices: DataField[];
  /** What follows the parameters: the indices, then Type. */
  arity: DTerm;
  cons: DataCon[];
}
export interface ConstInfo { kind: 'type' | 'con' | 'elim'; data: DataSig; con?: number }

// ---------- constructors ----------

export const TYPE: DTerm = { tag: 'Sort', sort: 'Type' };
export const KIND: DTerm = { tag: 'Sort', sort: 'Kind' };
export const NAT: DTerm = { tag: 'Base', name: 'Nat' };
export const BOOL: DTerm = { tag: 'Base', name: 'Bool' };
export const UNIT: DTerm = { tag: 'Base', name: 'Unit' };
export const EMPTY: DTerm = { tag: 'Base', name: 'Empty' };
export const ZERO: DTerm = { tag: 'Zero' };
export const dv = (name: string): DTerm => ({ tag: 'Var', name });
export const dapp = (fn: DTerm, ...args: DTerm[]): DTerm => args.reduce<DTerm>((f, a) => ({ tag: 'App', fn: f, arg: a }), fn);
export const pi = (name: string, dom: DTerm, cod: DTerm): DTerm => ({ tag: 'Pi', name, dom, cod });
export const sigma = (name: string, dom: DTerm, cod: DTerm): DTerm => ({ tag: 'Sigma', name, dom, cod });
export const dsucc = (arg: DTerm): DTerm => ({ tag: 'Succ', arg });
export function numeral(n: number): DTerm {
  let t = ZERO;
  for (let i = 0; i < n; i++) t = dsucc(t);
  return t;
}

/** The number a closed numeral stands for, or null. */
export function numeralValue(t: DTerm): number | null {
  let n = 0;
  while (t.tag === 'Succ') { t = t.arg; n++; }
  return t.tag === 'Zero' ? n : null;
}

// ---------- variables and substitution ----------

/** The subterms of a term, with the key that leads to each, and the variables each one binds. */
export function children(t: DTerm): { key: string; term: DTerm; binds: string[] }[] {
  switch (t.tag) {
    case 'Pi': case 'Sigma': return [{ key: 'dom', term: t.dom, binds: [] }, { key: 'cod', term: t.cod, binds: [t.name] }];
    case 'Lam': return [...(t.ann ? [{ key: 'ann', term: t.ann, binds: [] }] : []), { key: 'body', term: t.body, binds: [t.name] }];
    case 'App': return [{ key: 'fn', term: t.fn, binds: [] }, { key: 'arg', term: t.arg, binds: [] }];
    case 'Pair': return [{ key: 'fst', term: t.fst, binds: [] }, { key: 'snd', term: t.snd, binds: [] }];
    case 'Fst': case 'Snd': case 'Succ': case 'Absurd': return [{ key: 'arg', term: t.arg, binds: [] }];
    case 'If': return [{ key: 'cond', term: t.cond, binds: [] }, { key: 'then', term: t.then, binds: [] }, { key: 'else', term: t.else, binds: [] }];
    case 'NatRec': return [{ key: 'scrut', term: t.scrut, binds: [] }, { key: 'zero', term: t.zero, binds: [] }, { key: 'succ', term: t.succ, binds: [t.k, t.r] }];
    case 'Ann': return [{ key: 'term', term: t.term, binds: [] }, { key: 'type', term: t.type, binds: [] }];
    default: return [];
  }
}

/** Replace the children of a term (in the order `children` lists them). */
function withChildren(t: DTerm, kids: DTerm[]): DTerm {
  const r: Record<string, unknown> = { ...t };
  children(t).forEach((c, i) => { r[c.key] = kids[i]; });
  return r as DTerm;
}

export function freeVars(t: DTerm, out = new Set<string>(), bound: ReadonlySet<string> = new Set()): Set<string> {
  if (t.tag === 'Var') { if (!bound.has(t.name)) out.add(t.name); return out; }
  for (const c of children(t)) freeVars(c.term, out, c.binds.length ? new Set([...bound, ...c.binds]) : bound);
  return out;
}

export const occurs = (x: string, t: DTerm) => freeVars(t).has(x);

/** A name based on `base` that is not in `avoid`. */
export function fresh(base: string, avoid: ReadonlySet<string>): string {
  let n = base === '_' ? 'x' : base;
  while (avoid.has(n)) n += "'";
  return n;
}

/** Capture-avoiding simultaneous substitution. */
export function substMany(t: DTerm, m: ReadonlyMap<string, DTerm>): DTerm {
  if (m.size === 0) return t;
  if (t.tag === 'Var') return m.get(t.name) ?? t;
  const kids = children(t);
  if (!kids.length) return t;
  return withChildrenAndBinders(t, kids.map((c) => {
    if (!c.binds.length) return { term: substMany(c.term, m), binds: [] };
    // under binders: drop the substituted names they shadow, and rename the ones that would capture
    const inner = new Map(m);
    for (const b of c.binds) inner.delete(b);
    if (inner.size === 0) return { term: c.term, binds: c.binds };
    const fvs = new Set<string>();
    for (const [x, s] of inner) if (occurs(x, c.term)) freeVars(s, fvs);
    const avoid = new Set([...fvs, ...freeVars(c.term), ...inner.keys(), ...c.binds]);
    const binds = c.binds.map((b) => {
      if (!fvs.has(b)) return b;
      const b2 = fresh(b, avoid);
      avoid.add(b2);
      inner.set(b, dv(b2));
      return b2;
    });
    return { term: substMany(c.term, inner), binds };
  }));
}

/** Replace the children of a term and the names of the variables it binds. */
function withChildrenAndBinders(t: DTerm, kids: { term: DTerm; binds: string[] }[]): DTerm {
  const r = withChildren(t, kids.map((k) => k.term)) as DTerm & Record<string, unknown>;
  const binds = kids.flatMap((k) => k.binds);
  if (t.tag === 'Pi' || t.tag === 'Sigma' || t.tag === 'Lam') r.name = binds[0];
  if (t.tag === 'NatRec') { r.k = binds[0]; r.r = binds[1]; }
  return r;
}

export const subst = (t: DTerm, x: string, s: DTerm) => substMany(t, new Map([[x, s]]));

/** Rename the variables a binder binds, in its body, so that they avoid `avoid`. */
function binderBody(t: DTerm, avoid: ReadonlySet<string>): DTerm {
  const kids = children(t).map((c) => {
    if (!c.binds.length) return { term: c.term, binds: [] as string[] };
    const all = new Set([...avoid, ...freeVars(c.term)]);
    const m = new Map<string, DTerm>();
    const binds = c.binds.map((b) => {
      if (!avoid.has(b)) { all.add(b); return b; }
      const b2 = fresh(b, all);
      all.add(b2);
      m.set(b, dv(b2));
      return b2;
    });
    return { term: substMany(c.term, m), binds };
  });
  return withChildrenAndBinders(t, kids);
}

/** α-equivalence; annotations on λ are ignored. */
export function alphaEq(a: DTerm, b: DTerm): boolean {
  return aeq(a, b, new Map(), new Map(), 0);
}

function aeq(a: DTerm, b: DTerm, ea: Map<string, number>, eb: Map<string, number>, d: number): boolean {
  if (a.tag === 'Var') {
    if (b.tag !== 'Var') return false;
    const i = ea.get(a.name), j = eb.get(b.name);
    return i === undefined && j === undefined ? a.name === b.name : i === j;
  }
  if (a.tag !== b.tag) return false;
  if (a.tag === 'Sort') return a.sort === (b as typeof a).sort;
  if (a.tag === 'Base' || a.tag === 'Const') return a.name === (b as typeof a).name;
  const ka = children(a).filter((c) => c.key !== 'ann'), kb = children(b).filter((c) => c.key !== 'ann');
  if (ka.length !== kb.length) return false;
  return ka.every((c, i) => {
    if (!c.binds.length) return aeq(c.term, kb[i].term, ea, eb, d);
    const ea2 = new Map(ea), eb2 = new Map(eb);
    c.binds.forEach((x, j) => { ea2.set(x, d + j); eb2.set(kb[i].binds[j], d + j); });
    return aeq(c.term, kb[i].term, ea2, eb2, d + c.binds.length);
  });
}

// ---------- computation ----------

/** The definitions the evaluator may unfold (δ), by name. */
export type Defs = ReadonlyMap<string, DTerm>;

export class NormalizeError extends Error {}

/** How many reductions normalization may do before giving up. Well-typed terms always terminate. */
const FUEL = 200_000;
interface Fuel { n: number }
const tick = (f: Fuel) => { if (--f.n < 0) throw new NormalizeError('gave up computing: the term is too large'); };

/** Weak head normal form: reduce until the outermost constructor is not a redex. */
export function whnf(t: DTerm, defs: Defs, bound: ReadonlySet<string> = new Set(), fuel: Fuel = { n: FUEL }): DTerm {
  for (;;) {
    switch (t.tag) {
      case 'Var': {
        const d = !bound.has(t.name) ? defs.get(t.name) : undefined;
        if (!d) return t;
        tick(fuel); t = d; continue;
      }
      case 'Ann': t = t.term; continue;
      case 'App': {
        const f = whnf(t.fn, defs, bound, fuel);
        if (f.tag !== 'Lam') {
          const app: DTerm = f === t.fn ? t : { tag: 'App', fn: f, arg: t.arg };
          // ι: an eliminator applied to a constructor (chapter 20)
          const r = iotaStep(app, (u) => whnf(u, defs, bound, fuel));
          if (!r) return app;
          if (!r.reduct) return r.target === t.arg ? app : { tag: 'App', fn: f, arg: r.target };
          tick(fuel); t = r.reduct; continue;
        }
        tick(fuel); t = subst(f.body, f.name, t.arg); continue;
      }
      case 'Fst': case 'Snd': {
        const p = whnf(t.arg, defs, bound, fuel);
        if (p.tag !== 'Pair') return p === t.arg ? t : { tag: t.tag, arg: p };
        tick(fuel); t = t.tag === 'Fst' ? p.fst : p.snd; continue;
      }
      case 'If': {
        const c = whnf(t.cond, defs, bound, fuel);
        if (c.tag === 'True') { tick(fuel); t = t.then; continue; }
        if (c.tag === 'False') { tick(fuel); t = t.else; continue; }
        return c === t.cond ? t : { ...t, cond: c };
      }
      case 'NatRec': {
        const s = whnf(t.scrut, defs, bound, fuel);
        if (s.tag === 'Zero') { tick(fuel); t = t.zero; continue; }
        if (s.tag === 'Succ') {
          tick(fuel);
          t = substMany(t.succ, new Map([[t.k, s.arg], [t.r, { ...t, scrut: s.arg }]]));
          continue;
        }
        return s === t.scrut ? t : { ...t, scrut: s };
      }
      default: return t;
    }
  }
}

/** The normal form: reduce everywhere, under binders too. */
export function normalize(t: DTerm, defs: Defs, bound: ReadonlySet<string> = new Set(), fuel: Fuel = { n: FUEL }): DTerm {
  const w = whnf(t, defs, bound, fuel);
  const kids = children(w);
  if (!kids.length) return w;
  return withChildren(w, kids.map((c) => normalize(c.term, defs, c.binds.length ? new Set([...bound, ...c.binds]) : bound, fuel)));
}

/** Are two terms equal up to computation (definitional equality)? */
export function convertible(a: DTerm, b: DTerm, defs: Defs, bound: ReadonlySet<string> = new Set()): boolean {
  return alphaEq(a, b) || alphaEq(normalize(a, defs, bound), normalize(b, defs, bound));
}

export type Path = string[];

export interface DStep {
  before: DTerm;
  after: DTerm;
  /** Where the redex is. */
  path: Path;
  rule: string;
  /** δ: the name of the unfolded definition. */
  unfolded?: string;
}

/** One step of normal-order reduction (leftmost outermost redex first), or null for a normal form. */
export function step(t: DTerm, defs: Defs, bound: ReadonlySet<string> = new Set()): DStep | null {
  const r = stepAt(t, defs, bound);
  return r && { before: t, after: r.term, path: r.path, rule: r.rule, unfolded: r.unfolded };
}

function stepAt(t: DTerm, defs: Defs, bound: ReadonlySet<string>): { term: DTerm; path: Path; rule: string; unfolded?: string } | null {
  const here = (term: DTerm, rule: string, unfolded?: string) => ({ term, path: [], rule, unfolded });
  switch (t.tag) {
    case 'Var': {
      const d = !bound.has(t.name) ? defs.get(t.name) : undefined;
      return d ? here(d, 'δ', t.name) : null;
    }
    case 'Ann': return here(t.term, 'E-Ann');
    case 'App': {
      if (t.fn.tag === 'Lam') return here(subst(t.fn.body, t.fn.name, t.arg), 'β');
      const r = iotaStep(t, (u) => u);
      if (r?.reduct) return here(r.reduct, 'ι');
      // an eliminator computes its target first
      if (r) {
        const s = stepAt(t.arg, defs, bound);
        if (s) return { ...s, term: { ...t, arg: s.term }, path: ['arg', ...s.path] };
      }
      break;
    }
    case 'Fst': if (t.arg.tag === 'Pair') return here(t.arg.fst, 'E-Fst'); break;
    case 'Snd': if (t.arg.tag === 'Pair') return here(t.arg.snd, 'E-Snd'); break;
    case 'If':
      if (t.cond.tag === 'True') return here(t.then, 'E-IfTrue');
      if (t.cond.tag === 'False') return here(t.else, 'E-IfFalse');
      break;
    case 'NatRec':
      if (t.scrut.tag === 'Zero') return here(t.zero, 'E-NatRec0');
      if (t.scrut.tag === 'Succ') return here(substMany(t.succ, new Map([[t.k, t.scrut.arg], [t.r, { ...t, scrut: t.scrut.arg }]])), 'E-NatRecS');
      break;
  }
  const kids = children(t);
  for (const [i, c] of kids.entries()) {
    if (c.key === 'ann') continue;
    const r = stepAt(c.term, defs, c.binds.length ? new Set([...bound, ...c.binds]) : bound);
    if (r) {
      const ks = kids.map((k) => k.term);
      ks[i] = r.term;
      return { ...r, term: withChildren(t, ks), path: [c.key, ...r.path] };
    }
  }
  return null;
}

/** Normal-order reduction to the normal form, at most `max` steps. */
export function trace(t: DTerm, defs: Defs, max = 3000): { steps: DStep[]; final: DTerm; done: boolean } {
  const steps: DStep[] = [];
  let cur = t;
  while (steps.length < max) {
    const s = step(cur, defs);
    if (!s) return { steps, final: cur, done: true };
    steps.push(s);
    cur = s.after;
  }
  return { steps, final: cur, done: false };
}

export function subtermAt(t: DTerm, path: Path): DTerm {
  let cur: DTerm = t;
  for (const k of path) cur = (cur as unknown as Record<string, DTerm>)[k];
  return cur;
}

// ---------- folding definitions back, for display ----------

/** A definition with parameters, seen as a pattern: its body, normalized, with the parameters free. */
export interface FoldPattern {
  name: string; params: string[]; body: DTerm;
  /** The definitions the body mentions. */
  free: string[];
}

/**
 * The patterns of the definitions that are worth folding back when a type is displayed: those
 * with parameters whose body uses all of them (like Vec or plus), and closed types.
 */
export function foldPatterns(defs: { name: string; term: DTerm; type: DTerm | null }[]): FoldPattern[] {
  const pats: FoldPattern[] = [];
  const env = new Map<string, DTerm>();
  for (const d of defs) {
    env.set(d.name, d.term);
    const params: string[] = [];
    let body = d.term;
    while (body.tag === 'Lam') { params.push(body.name); body = body.body; }
    if (new Set(params).size !== params.length) continue;
    const isType = d.type?.tag === 'Sort';
    if (!params.length && !isType) continue;
    let nf: DTerm;
    try { nf = normalize(body, env, new Set(params), { n: 20_000 }); } catch { continue; }
    if (nf.tag === 'Var' || nf.tag === 'Base' || nf.tag === 'Sort') continue;
    // a body that applies a parameter, like f A, would match every application
    let head: DTerm = nf;
    while (head.tag === 'App') head = head.fn;
    if (head.tag === 'Var' && params.includes(head.name)) continue;
    const fv = freeVars(nf);
    if (!params.every((p) => fv.has(p))) continue;
    const body2 = fold(nf, pats, new Set(params));
    pats.push({ name: d.name, params, body: body2, free: [...freeVars(body2)].filter((x) => !params.includes(x)) });
  }
  return pats;
}

/**
 * Replace, bottom-up, each subterm that is an instance of a definition's body by the definition applied.
 * The result is convertible with the term. `bound`: names bound around the term, which hide definitions.
 */
export function fold(t: DTerm, pats: readonly FoldPattern[], bound: ReadonlySet<string> = new Set()): DTerm {
  if (!pats.length) return t;
  const kids = children(t);
  const t2 = kids.length ? withChildren(t, kids.map((c) => fold(c.term, pats, c.binds.length ? new Set([...bound, ...c.binds]) : bound))) : t;
  for (let i = pats.length - 1; i >= 0; i--) {
    const p = pats[i];
    if (bound.has(p.name) || p.free.some((x) => bound.has(x))) continue;
    const sub = new Map<string, DTerm>();
    if (matchPat(p.body, t2, new Set(p.params), sub, new Map(), new Map(), 0)) return dapp(dv(p.name), ...p.params.map((x) => sub.get(x)!));
  }
  return t2;
}

/** Fold the subterms of a term, but not the term itself (which keeps its outermost constructor). */
export function foldInside(t: DTerm, pats: readonly FoldPattern[]): DTerm {
  const kids = children(t);
  return kids.length ? withChildren(t, kids.map((c) => fold(c.term, pats, new Set(c.binds)))) : t;
}

/** The patterns that can be used in a context: neither the definition nor what its body mentions is hidden by a variable. */
export function patternsIn(ctx: Ctx, pats: readonly FoldPattern[]): FoldPattern[] {
  const defs = defsOf(ctx);
  return pats.filter((p) => defs.has(p.name) && p.free.every((x) => defs.has(x)));
}

function matchPat(p: DTerm, t: DTerm, params: ReadonlySet<string>, sub: Map<string, DTerm>, ep: Map<string, number>, et: Map<string, number>, d: number): boolean {
  if (p.tag === 'Var') {
    if (ep.has(p.name)) return t.tag === 'Var' && et.get(t.name) === ep.get(p.name);
    if (params.has(p.name)) {
      for (const x of freeVars(t)) if (et.has(x)) return false;
      const prev = sub.get(p.name);
      if (prev) return alphaEq(prev, t);
      sub.set(p.name, t);
      return true;
    }
    return t.tag === 'Var' && !et.has(t.name) && t.name === p.name;
  }
  if (p.tag !== t.tag) return false;
  if (p.tag === 'Sort') return p.sort === (t as typeof p).sort;
  if (p.tag === 'Base' || p.tag === 'Const') return p.name === (t as typeof p).name;
  const kp = children(p).filter((c) => c.key !== 'ann'), kt = children(t).filter((c) => c.key !== 'ann');
  if (kp.length !== kt.length) return false;
  return kp.every((c, i) => {
    if (!c.binds.length) return matchPat(c.term, kt[i].term, params, sub, ep, et, d);
    const ep2 = new Map(ep), et2 = new Map(et);
    c.binds.forEach((x, j) => { ep2.set(x, d + j); et2.set(kt[i].binds[j], d + j); });
    return matchPat(c.term, kt[i].term, params, sub, ep2, et2, d + c.binds.length);
  });
}

// ---------- printing ----------

const MARK_START = '\u0001', MARK_END = '\u0002';

/** Print a term with as few parentheses as possible. */
export function printD(t: DTerm, opts: { ascii?: boolean } = {}): string {
  return pr(t, 0, opts.ascii ?? false, null, []);
}

/**
 * The arrow chain of a type, one piece per binder and the final codomain last, so that a long Π
 * type can be shown one binder per line. Joined with " → ", the pieces are printD(t).
 */
export function printPiChain(t: DTerm, opts: { ascii?: boolean } = {}): string[] {
  const ascii = opts.ascii ?? false, parts: string[] = [];
  let cur = t;
  while (cur.tag === 'Pi') {
    parts.push(occurs(cur.name, cur.cod) ? `(${cur.name} : ${pr(cur.dom, 0, ascii, null, [])})` : pr(cur.dom, 2, ascii, null, []));
    cur = cur.cod;
  }
  parts.push(pr(cur, parts.length ? 1 : 0, ascii, null, []));
  return parts;
}

/** Print a term, and say where the subterm at `mark` is in the text. */
export function printMarked(t: DTerm, mark: Path): { text: string; start: number; end: number } {
  const s = pr(t, 0, false, mark, []);
  const start = s.indexOf(MARK_START), end = s.indexOf(MARK_END);
  const text = s.replace(MARK_START, '').replace(MARK_END, '');
  return start < 0 ? { text, start: -1, end: -1 } : { text, start, end: end - 1 };
}

// precedences: 0 binders (λ, natrec, if) · 1 arrows · 2 products · 3 application · 4 atoms
function pr(t: DTerm, prec: number, ascii: boolean, mark: Path | null, path: Path): string {
  const s = pr1(t, prec, ascii, mark, path);
  return mark && mark.length === path.length && mark.every((k, i) => k === path[i]) ? MARK_START + s + MARK_END : s;
}

function pr1(t: DTerm, prec: number, ascii: boolean, mark: Path | null, path: Path): string {
  const sub = (key: string, u: DTerm, p: number) => pr(u, p, ascii, mark, [...path, key]);
  const paren = (s: string, p: number) => prec > p ? `(${s})` : s;
  const arrow = ascii ? '->' : '→', times = ascii ? '*' : '×', lam = ascii ? '\\' : 'λ', darrow = ascii ? '=>' : '⇒';
  switch (t.tag) {
    case 'Var': case 'Const': return t.name;
    case 'Sort': return t.sort;
    case 'Base': return t.name;
    case 'Zero': return '0';
    case 'True': return 'true';
    case 'False': return 'false';
    case 'UnitV': return 'unit';
    case 'Succ': {
      const n = numeralValue(t);
      return n !== null ? String(n) : paren(`succ ${sub('arg', t.arg, 4)}`, 3);
    }
    case 'Fst': case 'Snd': case 'Absurd':
      return paren(`${t.tag.toLowerCase()} ${sub('arg', t.arg, 4)}`, 3);
    case 'App': return paren(`${sub('fn', t.fn, 3)} ${sub('arg', t.arg, 4)}`, 3);
    case 'Pair': {
      // (a, (b, c)) is printed (a, b, c)
      const parts: string[] = [];
      let cur: DTerm = t, p: Path = path;
      while (cur.tag === 'Pair' && !(mark && p.length && mark.length === p.length && mark.every((k, i) => k === p[i]) && cur !== t)) {
        parts.push(pr(cur.fst, 0, ascii, mark, [...p, 'fst']));
        p = [...p, 'snd'];
        cur = cur.snd;
      }
      parts.push(pr(cur, 0, ascii, mark, p));
      return `(${parts.join(', ')})`;
    }
    case 'Ann': return `(${sub('term', t.term, 0)} : ${sub('type', t.type, 0)})`;
    case 'Pi':
      if (occurs(t.name, t.cod)) return paren(`(${t.name} : ${sub('dom', t.dom, 0)}) ${arrow} ${sub('cod', t.cod, 1)}`, 1);
      return paren(`${sub('dom', t.dom, 2)} ${arrow} ${sub('cod', t.cod, 1)}`, 1);
    case 'Sigma':
      if (occurs(t.name, t.cod)) return paren(`(${t.name} : ${sub('dom', t.dom, 0)}) ${times} ${sub('cod', t.cod, 2)}`, 2);
      return paren(`${sub('dom', t.dom, 3)} ${times} ${sub('cod', t.cod, 2)}`, 2);
    case 'Lam': {
      // λx y. t for nested λs without annotations
      if (t.ann) return paren(`${lam}${t.name}:${sub('ann', t.ann, 1)}. ${sub('body', t.body, 0)}`, 0);
      const names = [t.name];
      let body: DTerm = t.body, p: Path = [...path, 'body'];
      const marked = (q: Path) => mark && mark.length === q.length && mark.every((k, i) => k === q[i]);
      while (body.tag === 'Lam' && !body.ann && !marked(p)) { names.push(body.name); body = body.body; p = [...p, 'body']; }
      return paren(`${lam}${names.join(' ')}. ${pr(body, 0, ascii, mark, p)}`, 0);
    }
    case 'If': return paren(`if ${sub('cond', t.cond, 0)} then ${sub('then', t.then, 0)} else ${sub('else', t.else, 0)}`, 0);
    case 'NatRec':
      return paren(`natrec ${sub('scrut', t.scrut, 4)} of 0 ${darrow} ${sub('zero', t.zero, 1)} | succ ${t.k}, ${t.r} ${darrow} ${sub('succ', t.succ, 0)}`, 0);
  }
}

// ---------- parsing ----------

type TokKind = 'ident' | 'num' | 'kw' | 'sym' | 'eof';
interface Token { kind: TokKind; text: string; line: number; col: number }

export const PI_KEYWORDS: ReadonlySet<string> = new Set(['let', 'postulate', 'Type', 'Nat', 'Bool', 'Unit', 'Empty', 'succ', 'true', 'false', 'if', 'then', 'else',
  'natrec', 'of', 'fst', 'snd', 'unit', 'absurd', 'forall', 'exists', 'data', 'where', 'unsafe']);
const SYMS: Record<string, string> = { 'λ': '\\', '→': '->', '⇒': '=>', '×': '*' };

function tokenize(src: string): Token[] {
  const toks: Token[] = [];
  for (const [ln, s] of src.split('\n').entries()) {
    let i = 0;
    while (i < s.length) {
      const c = s[i];
      if (c === ' ' || c === '\t' || c === '\r') { i++; continue; }
      if (s.startsWith('--', i)) break;
      const tok = (kind: TokKind, text: string, len = text.length) => { toks.push({ kind, text, line: ln + 1, col: i }); i += len; };
      const id = /^[A-Za-z_][A-Za-z0-9_']*/.exec(s.slice(i));
      if (id) { tok(PI_KEYWORDS.has(id[0]) ? 'kw' : 'ident', id[0]); continue; }
      const num = /^[0-9]+/.exec(s.slice(i));
      if (num) { tok('num', num[0]); continue; }
      if (s.startsWith('->', i)) { tok('sym', '->'); continue; }
      if (s.startsWith('=>', i)) { tok('sym', '=>'); continue; }
      if (c === '∀') { tok('kw', 'forall', 1); continue; }
      if (c === '∃') { tok('kw', 'exists', 1); continue; }
      if (SYMS[c]) { tok('sym', SYMS[c], 1); continue; }
      if ('\\.():=,*|'.includes(c)) { tok('sym', c); continue; }
      throw new ParseError(`unexpected character '${c}'`, ln + 1, i);
    }
  }
  return toks;
}

const describe = (t: Token) => t.kind === 'eof' ? 'the end of the input' : `'${t.text}'`;
const ATOM_START = new Set(['(', 'Type', 'Nat', 'Bool', 'Unit', 'Empty', 'true', 'false', 'unit']);

class DParser {
  i = 0;
  constructor(private toks: Token[], private end: Token) {}
  peek(o = 0): Token { return this.toks[this.i + o] ?? this.end; }
  next(): Token { return this.toks[this.i++] ?? this.end; }
  is(text: string, o = 0): boolean { const t = this.peek(o); return (t.kind === 'sym' || t.kind === 'kw') && t.text === text; }
  fail(msg: string, t = this.peek()): never { throw new ParseError(msg, t.line, t.col); }
  expect(text: string, what = `'${text}'`): Token {
    if (!this.is(text)) this.fail(`expected ${what}, found ${describe(this.peek())}`);
    return this.next();
  }
  atEnd() { return this.peek().kind === 'eof'; }
  /** The tokens not read yet. */
  rest(): Token[] { return this.toks.slice(this.i); }
  ident(what = 'a name'): string {
    const t = this.peek();
    if (t.kind !== 'ident') this.fail(`expected ${what}, found ${describe(t)}`);
    this.next();
    return t.text;
  }

  term(): DTerm {
    if (this.is('\\')) return this.lambda();
    if (this.is('natrec')) return this.natrec();
    if (this.is('if')) {
      this.next();
      const cond = this.term();
      this.expect('then');
      const then = this.term();
      this.expect('else');
      return { tag: 'If', cond, then, else: this.term() };
    }
    if (this.is('forall') || this.is('exists')) return this.quantifier();
    return this.arrow();
  }

  /** Groups of binders (x y : A) (z : B) … */
  groups(): { name: string; type: DTerm }[] {
    const out: { name: string; type: DTerm }[] = [];
    while (this.is('(') && this.peek(1).kind === 'ident') {
      let j = 1;
      while (this.peek(j).kind === 'ident') j++;
      if (!this.is(':', j)) break;
      this.next();
      const names: string[] = [];
      while (this.peek().kind === 'ident') names.push(this.next().text);
      this.expect(':');
      const type = this.term();
      this.expect(')');
      for (const name of names) out.push({ name, type });
    }
    return out;
  }

  /** Binder groups followed by one of `follow`, or null (and nothing consumed). */
  tryGroups(follow: string): { name: string; type: DTerm }[] | null {
    const save = this.i;
    try {
      const g = this.groups();
      if (g.length && this.is(follow)) return g;
    } catch (e) {
      if (!(e instanceof ParseError)) throw e;
    }
    this.i = save;
    return null;
  }

  arrow(): DTerm {
    const g = this.tryGroups('->');
    if (g) {
      this.next();
      const cod = this.term();
      return g.reduceRight((b, { name, type }) => pi(name, type, b), cod);
    }
    const left = this.product();
    if (this.is('->')) { this.next(); return pi('_', left, this.term()); }
    return left;
  }

  product(): DTerm {
    const g = this.tryGroups('*');
    if (g) {
      this.next();
      const cod = this.product();
      return g.reduceRight((b, { name, type }) => sigma(name, type, b), cod);
    }
    const left = this.application();
    if (this.is('*')) { this.next(); return sigma('_', left, this.product()); }
    return left;
  }

  startsAtom(): boolean {
    const t = this.peek();
    return t.kind === 'ident' || t.kind === 'num' || ((t.kind === 'kw' || t.kind === 'sym') && ATOM_START.has(t.text));
  }

  application(): DTerm {
    let t: DTerm;
    const k = this.peek();
    if (k.kind === 'kw' && (k.text === 'succ' || k.text === 'fst' || k.text === 'snd' || k.text === 'absurd')) {
      this.next();
      if (!this.startsAtom()) this.fail(`expected the argument of ${k.text}, found ${describe(this.peek())}`);
      const arg = this.atom();
      t = k.text === 'succ' ? { tag: 'Succ', arg } : k.text === 'fst' ? { tag: 'Fst', arg } : k.text === 'snd' ? { tag: 'Snd', arg } : { tag: 'Absurd', arg };
    } else {
      if (!this.startsAtom()) this.fail(`expected a term, found ${describe(this.peek())}`);
      t = this.atom();
    }
    while (this.startsAtom()) t = { tag: 'App', fn: t, arg: this.atom() };
    return t;
  }

  atom(): DTerm {
    const t = this.next();
    if (t.kind === 'ident') return dv(t.text);
    if (t.kind === 'num') return numeral(Number(t.text));
    switch (t.text) {
      case 'Type': return TYPE;
      case 'Nat': case 'Bool': case 'Unit': case 'Empty': return { tag: 'Base', name: t.text };
      case 'true': return { tag: 'True' };
      case 'false': return { tag: 'False' };
      case 'unit': return { tag: 'UnitV' };
      case '(': {
        const first = this.term();
        if (this.is(':')) {
          this.next();
          const type = this.term();
          this.expect(')');
          return { tag: 'Ann', term: first, type };
        }
        const parts = [first];
        while (this.is(',')) { this.next(); parts.push(this.term()); }
        this.expect(')', parts.length > 1 ? "',' or ')'" : "')'");
        return parts.reduceRight((snd, fst) => ({ tag: 'Pair', fst, snd }));
      }
    }
    return this.fail(`expected a term, found ${describe(t)}`, t);
  }

  lambda(): DTerm {
    this.next();
    const binders: { name: string; type: DTerm | null }[] = [];
    if (this.is('(')) {
      binders.push(...this.groups());
      if (!binders.length) this.fail("expected parameters (x : A)");
    } else {
      const names: string[] = [];
      while (this.peek().kind === 'ident') names.push(this.next().text);
      if (!names.length) this.fail(`expected a parameter name, found ${describe(this.peek())}`);
      let type: DTerm | null = null;
      if (this.is(':')) { this.next(); type = this.term(); }
      for (const name of names) binders.push({ name, type });
    }
    this.expect('.', "'.' after the parameters");
    const body = this.term();
    return binders.reduceRight<DTerm>((b, { name, type }) => ({ tag: 'Lam', name, ann: type, body: b }), body);
  }

  quantifier(): DTerm {
    const all = this.next().text === 'forall';
    let bs: { name: string; type: DTerm }[];
    if (this.is('(')) bs = this.groups();
    else {
      const names: string[] = [];
      while (this.peek().kind === 'ident') names.push(this.next().text);
      if (!names.length) this.fail(`expected a variable, found ${describe(this.peek())}`);
      this.expect(':', "':' and the type of the variable");
      const type = this.term();
      bs = names.map((name) => ({ name, type }));
    }
    this.expect('.', "'.' after the variables");
    const body = this.term();
    return bs.reduceRight((b, { name, type }) => all ? pi(name, type, b) : sigma(name, type, b), body);
  }

  natrec(): DTerm {
    this.next();
    const scrut = this.application();
    this.expect('of', "'of' after the number");
    if (this.is('|')) this.next();
    const z = this.peek();
    if (z.kind !== 'num' || z.text !== '0') this.fail(`expected '0 =>', the case for zero, found ${describe(z)}`);
    this.next();
    this.expect('=>');
    const zero = this.term();
    this.expect('|', "'|' and the case for succ");
    this.expect('succ', "'succ k, r =>', the case for a successor");
    const k = this.ident('a name for the predecessor');
    this.expect(',', "',' and a name for the result of the recursive call (succ k, r =>)");
    const r = this.ident('a name for the result of the recursive call');
    this.expect('=>');
    return { tag: 'NatRec', scrut, zero, k, r, succ: this.term() };
  }
}

export interface DItemSrc {
  kind: 'def' | 'postulate' | 'main' | 'data';
  name: string | null;
  /** The declared type (with the parameters, as a Π), if any. */
  type: DTerm | null;
  /** The definition (with the parameters, as λs); null for a postulate. */
  term: DTerm | null;
  line: number;
  /** For a data declaration: the declaration (its `type` is the type of the type it declares). */
  data?: DataSig;
}
export interface DProgram { items: DItemSrc[] }

/** Replace the names of the constants declared by data declarations by the constants themselves. */
function resolve(t: DTerm, consts: ReadonlyMap<string, ConstInfo>, bound: ReadonlySet<string> = new Set()): DTerm {
  if (!consts.size) return t;
  if (t.tag === 'Var') {
    const c = bound.has(t.name) ? undefined : consts.get(t.name);
    return c ? { tag: 'Const', name: t.name, info: c } : t;
  }
  const kids = children(t);
  if (!kids.length) return t;
  return withChildren(t, kids.map((c) => resolve(c.term, consts, c.binds.length ? new Set([...bound, ...c.binds]) : bound)));
}

/** A name for an argument that has none (A -> B): from the name of its type, List A gives l. */
function nameFor(type: DTerm, avoid: Set<string>): string {
  let h = type;
  while (h.tag === 'App') h = h.fn;
  const base = h.tag === 'Var' || h.tag === 'Const' || h.tag === 'Base' ? h.name[0].toLowerCase() : h.tag === 'Pi' ? 'f' : 'x';
  const x = fresh(/[a-z]/.test(base) ? base : 'x', avoid);
  avoid.add(x);
  return x;
}

/** The binders of a Π type, named, and what is after them. */
function telescope(t: DTerm, avoid: Set<string>): { binders: DataField[]; rest: DTerm } {
  const binders: DataField[] = [];
  while (t.tag === 'Pi') {
    binders.push({ name: t.name === '_' ? nameFor(t.dom, avoid) : t.name, type: t.dom });
    t = t.cod;
  }
  return { binders, rest: t };
}

/** All the names bound or free in a term. */
function allNames(t: DTerm, out: Set<string>): Set<string> {
  freeVars(t, out);
  for (const c of children(t)) { c.binds.forEach((b) => out.add(b)); allNames(c.term, out); }
  return out;
}

/** Parse the rest of a data declaration, after its name and parameters. */
function parseData(p: DParser, name: string, params: { name: string; type: DTerm }[], unsafe: boolean, line: number, consts: Map<string, ConstInfo>): DataSig {
  let arity: DTerm = TYPE;
  const typed = p.is(':');
  if (typed) { p.next(); arity = p.term(); }
  p.expect('where', typed ? "'where' and the constructors" : "':' and its type, or 'where'");
  // the constructors: | name : type, …
  const toks = p.rest();
  const starts: number[] = [];
  toks.forEach((t, i) => {
    if (t.kind === 'sym' && t.text === '|' && toks[i + 1]?.kind === 'ident' && toks[i + 2]?.kind === 'sym' && toks[i + 2].text === ':') starts.push(i);
  });
  if (toks.length && starts[0] !== 0) throw new ParseError(`expected '| name : type', a constructor, found '${toks[0].text}'`, toks[0].line, toks[0].col);
  const sig: DataSig = { name, elim: `elim${name}`, line, unsafe, params: [], indices: [], arity, cons: [] };
  const inner = new Map(consts);
  inner.set(name, { kind: 'type', data: sig });
  const ps = params.map((b) => ({ name: b.name, type: resolve(b.type, consts) }));
  sig.params = ps;
  sig.arity = resolve(arity, consts, new Set(ps.map((b) => b.name)));
  const raw = starts.map((s, k) => {
    const seg = toks.slice(s + 1, starts[k + 1] ?? toks.length);
    const last = seg[seg.length - 1];
    const q = new DParser(seg, { kind: 'eof', text: '', line: last.line, col: last.col + last.text.length });
    const cname = q.ident('the name of a constructor');
    q.expect(':');
    const type = q.term();
    if (!q.atEnd()) q.fail(`unexpected ${describe(q.peek())}`);
    return { name: cname, line: seg[0].line, type: resolve(type, inner, new Set(ps.map((b) => b.name))) };
  });
  const avoid = new Set<string>([name, ...ps.map((b) => b.name), ...raw.map((c) => c.name)]);
  allNames(sig.arity, avoid);
  sig.indices = telescope(sig.arity, avoid).binders;
  for (const c of raw) {
    const av = new Set(avoid);
    allNames(c.type, av);
    const { binders, rest } = telescope(c.type, av);
    const sp = spineOf(rest);
    const ok = sp.head.tag === 'Const' && sp.head.info.data === sig && sp.head.info.kind === 'type' && sp.args.length === ps.length + sig.indices.length
      && ps.every((b, i) => sp.args[i].tag === 'Var' && (sp.args[i] as { name: string }).name === b.name);
    sig.cons.push({ name: c.name, line: c.line, type: c.type, fields: binders, result: ok ? sp.args.slice(ps.length) : null });
  }
  return sig;
}

/** Parse a program. Throws `ParseError`. */
export function parsePi(src: string): DProgram {
  const toks = tokenize(src);
  const groups: Token[][] = [];
  let lastLine = 0;
  for (const t of toks) {
    if (t.line !== lastLine && t.col === 0) groups.push([]);
    if (!groups.length) throw new ParseError('the first line of a program must not be indented', t.line, t.col);
    groups[groups.length - 1].push(t);
    lastLine = t.line;
  }
  const items: DItemSrc[] = [];
  const names = new Set<string>();
  /** The constants declared so far by data declarations. */
  const consts = new Map<string, ConstInfo>();
  const res = (t: DTerm | null) => t && resolve(t, consts);
  for (const [k, g] of groups.entries()) {
    const last = g[g.length - 1];
    const p = new DParser(g, { kind: 'eof', text: '', line: last.line, col: last.col + last.text.length });
    const first = g[0];
    const done = () => { if (!p.atEnd()) p.fail(`unexpected ${describe(p.peek())}`); };
    const declare = (name: string) => {
      if (names.has(name)) throw new ParseError(`'${name}' is already defined`, first.line, first.col);
      names.add(name);
    };
    if (p.is('postulate')) {
      p.next();
      const name = p.ident('the name of the constant');
      p.expect(':', "':' and its type");
      const type = p.term();
      done();
      declare(name);
      items.push({ kind: 'postulate', name, type: res(type), term: null, line: first.line });
    } else if (p.is('data') || p.is('unsafe')) {
      const unsafe = p.is('unsafe');
      p.next();
      if (unsafe) p.expect('data', "'data' after unsafe");
      const name = p.ident('the name of the type');
      const params = p.groups();
      const sig = parseData(p, name, params, unsafe, first.line, consts);
      for (const n of [name, ...sig.cons.map((c) => c.name), sig.elim]) declare(n);
      consts.set(name, { kind: 'type', data: sig });
      sig.cons.forEach((c, j) => consts.set(c.name, { kind: 'con', data: sig, con: j }));
      consts.set(sig.elim, { kind: 'elim', data: sig });
      const type = sig.params.reduceRight((b, { name, type: A }) => pi(name, A, b), sig.arity);
      items.push({ kind: 'data', name, type, term: null, line: first.line, data: sig });
    } else if (p.is('let')) {
      p.next();
      const name = p.ident('a name to define');
      const params = p.groups();
      let type: DTerm | null = null;
      if (p.is(':')) { p.next(); type = p.term(); }
      p.expect('=', type ? "'='" : "':' and a type, or '='");
      const body = p.term();
      done();
      declare(name);
      // let f (x : A) : B = t  is  let f : (x : A) -> B = \x. t; without B, the λs keep their annotations
      const term = params.reduceRight<DTerm>((b, { name, type: A }) => ({ tag: 'Lam', name, ann: type ? null : A, body: b }), body);
      const full = type && params.reduceRight((b, { name, type: A }) => pi(name, A, b), type);
      items.push({ kind: 'def', name, type: res(full), term: res(term), line: first.line });
    } else {
      if (k !== groups.length - 1) throw new ParseError('only the last item of a program can be an expression (did you forget to indent a line, or to write let?)', first.line, first.col);
      const term = p.term();
      done();
      items.push({ kind: 'main', name: null, type: null, term: res(term), line: first.line });
    }
  }
  return { items };
}

/** Parse a single term (free variables allowed). */
export function parsePiTerm(src: string): DTerm {
  const toks = tokenize(src.replace(/\n/g, ' '));
  const p = new DParser(toks, { kind: 'eof', text: '', line: 1, col: src.length });
  const t = p.term();
  if (!p.atEnd()) p.fail(`unexpected ${describe(p.peek())}`);
  return t;
}

export type PiParse = { ok: true; program: DProgram } | { ok: false; error: ParseError };
export function tryParsePi(src: string): PiParse {
  try { return { ok: true, program: parsePi(src) }; } catch (e) {
    if (e instanceof ParseError) return { ok: false, error: e };
    throw e;
  }
}

// ---------- type checking ----------

export interface Entry {
  name: string;
  type: DTerm;
  /** A definition's value (unfolded by δ when types are compared). */
  value?: DTerm;
  /** constant: declared by a data declaration (chapter 20). */
  kind: 'var' | 'def' | 'postulate' | 'constant';
}
export type Ctx = readonly Entry[];

/** The definitions visible in a context: a variable hides a definition of the same name. */
export function defsOf(ctx: Ctx): Map<string, DTerm> {
  const m = new Map<string, DTerm>();
  for (const e of ctx) { if (e.kind === 'def' && e.value) m.set(e.name, e.value); else m.delete(e.name); }
  return m;
}
const lookup = (ctx: Ctx, x: string) => { for (let i = ctx.length - 1; i >= 0; i--) if (ctx[i].name === x) return ctx[i]; return undefined; };

/** A place where the checker compared two types written differently, by computing. */
export interface Conv {
  ctx: Ctx;
  /** The term whose type was converted. */
  term: DTerm;
  /** The type the term has. */
  found: DTerm;
  /** The type it needed: an expected type, or (when `shape`) the found type's weak head normal form. */
  expected: DTerm;
  nfFound: DTerm | null;
  nfExpected: DTerm | null;
  ok: boolean;
  /** Set when the checker only needed to see the outermost constructor of the found type. */
  shape?: 'a function type' | 'a pair type' | 'a sort';
  /** The item of the program it belongs to. */
  item?: number;
  /** How the conversion algorithm decided found ≡ expected (chapter 19); not set for `shape`. */
  eq?: EqNode;
}

export interface DDeriv {
  ctx: Ctx;
  term: DTerm;
  /** The type, or null where checking failed. */
  type: DTerm | null;
  rule: string;
  /** Shown next to the rule: a substitution [x := u], a motive, … */
  side?: string;
  premises: DDeriv[];
  error?: string;
  conv?: Conv;
}

export interface DItem {
  kind: DItemSrc['kind'];
  name: string | null;
  line: number;
  /** Its type, or null if it doesn't check. */
  type: DTerm | null;
  /** The derivation that its declared type is a type (Γ ⊢ T : Type or Kind). */
  formation?: DDeriv;
  /** The derivation of its definition. */
  derivation?: DDeriv;
  /** Its value, for a definition. */
  term: DTerm | null;
  /** For a data declaration: its constructors, each with its type (null if it is rejected) and the derivation that it is a type. */
  cons?: { name: string; line: number; type: DTerm | null; formation: DDeriv }[];
  /** For a data declaration that is accepted: its eliminator and the eliminator's type. */
  elim?: { name: string; type: DTerm };
}

/** Where a closed term is stuck: an elimination applied to the wrong kind of value (the path to it), or null. */
export function stuckAt(t: DTerm, path: Path = []): Path | null {
  const isValue = (u: DTerm) => ['Lam', 'Pair', 'Zero', 'Succ', 'True', 'False', 'UnitV', 'Pi', 'Sigma', 'Base', 'Sort'].includes(u.tag);
  const wrong = (u: DTerm, ok: string[]) => isValue(u) && !ok.includes(u.tag);
  switch (t.tag) {
    case 'App': {
      if (wrong(t.fn, ['Lam'])) return path;
      // an eliminator applied to a value that is not a constructor
      const sp = spineOf(t);
      if (sp.head.tag === 'Const' && sp.head.info.kind === 'elim' && sp.args.length === constArity(sp.head.info)) {
        const tg = sp.args[sp.args.length - 1];
        if (isValue(tg)) return path;
      }
      break;
    }
    case 'Fst': case 'Snd': if (wrong(t.arg, ['Pair'])) return path; break;
    case 'If': if (wrong(t.cond, ['True', 'False'])) return path; break;
    case 'NatRec': if (wrong(t.scrut, ['Zero', 'Succ'])) return path; break;
    case 'Absurd': return path;
  }
  for (const c of children(t)) {
    const r = stuckAt(c.term, [...path, c.key]);
    if (r) return r;
  }
  return null;
}

export interface PiResult { items: DItem[]; convs: Conv[]; ctx: Ctx; patterns: FoldPattern[] }

export function firstError(d: DDeriv | undefined): DDeriv | null {
  if (!d) return null;
  if (d.error) return d;
  for (const p of d.premises) { const e = firstError(p); if (e) return e; }
  return null;
}

export const itemError = (it: DItem) => firstError(it.formation) ?? firstError(it.derivation) ?? it.cons?.map((c) => firstError(c.formation)).find(Boolean) ?? null;

// ---------- the corners of the λ-cube ----------

type SortName = 'Type' | 'Kind';

/** A corner of the λ-cube: which Π rules (s1, s2) the checker has, besides (Type, Type). */
export interface Corner {
  name: string;
  /** (Kind, Type): terms that depend on types, polymorphism. */
  poly: boolean;
  /** (Kind, Kind): types that depend on types, type operators. */
  ops: boolean;
  /** (Type, Kind): types that depend on terms, type families. */
  dep: boolean;
  /** Type : Type, and no Kind: every Π rule, and the logic is inconsistent (λ*). */
  typeInType?: boolean;
  /** LF (chapter 18): λP with nothing built in. No Nat, Bool, Unit, Empty or Σ, and no natrec or if: only Type, Π, λ, application and postulates. */
  pure?: boolean;
}

const corner = (name: string, poly: boolean, ops: boolean, dep: boolean, typeInType = false): Corner => ({ name, poly, ops, dep, ...(typeInType ? { typeInType } : {}) });
/** The eight corners, in the usual order: λ→ λ2 λω̲ λω on the left face, then the same with P. */
export const CORNERS: readonly Corner[] = [
  corner('λ→', false, false, false), corner('λ2', true, false, false), corner('λω̲', false, true, false), corner('λω', true, true, false),
  corner('λP', false, false, true), corner('λP2', true, false, true), corner('λPω̲', false, true, true), corner('λC', true, true, true),
];
/** Type : Type. */
export const STAR: Corner = corner('λ*', true, true, true, true);
export const LP = CORNERS[4], LC = CORNERS[7];
/** The logical framework: λP, and nothing else (chapter 18). */
export const LF: Corner = { ...LP, name: 'LF', pure: true };
export const cornerByName = (name: string): Corner | undefined => [...CORNERS, STAR, LF].find((c) => c.name === name || c.name.normalize('NFD').replace(/\u0332/g, '_') === name);

const RULES: Record<string, { key: 'poly' | 'ops' | 'dep'; what: string }> = {
  'Kind,Type': { key: 'poly', what: 'polymorphism, a term that depends on a type' },
  'Kind,Kind': { key: 'ops', what: 'a type operator, a type that depends on a type' },
  'Type,Kind': { key: 'dep', what: 'a type family, a type that depends on a term' },
};

/** The corners that have a rule (s1, s2), as text. */
function cornersWith(key: 'poly' | 'ops' | 'dep'): string {
  return CORNERS.filter((c) => c[key]).map((c) => c.name).join(', ');
}

/** What LF doesn't have, for a built-in construct: its rule and its name; null for Type, Π, λ, application, variables and annotations. */
function builtIn(t: DTerm): { rule: string; what: string } | null {
  switch (t.tag) {
    case 'Base': return { rule: 'T-Base', what: t.name };
    case 'Zero': case 'Succ': return { rule: t.tag === 'Zero' ? 'T-Zero' : 'T-Succ', what: 'numbers' };
    case 'True': case 'False': return { rule: t.tag === 'True' ? 'T-True' : 'T-False', what: 'booleans' };
    case 'UnitV': return { rule: 'T-Unit', what: 'unit' };
    case 'If': return { rule: 'T-If', what: 'if' };
    case 'NatRec': return { rule: 'T-NatRec', what: 'natrec' };
    case 'Absurd': return { rule: 'T-Absurd', what: 'absurd' };
    case 'Sigma': return { rule: 'T-Sigma', what: 'Σ types' };
    case 'Pair': return { rule: 'T-Pair', what: 'pairs' };
    case 'Fst': case 'Snd': return { rule: t.tag === 'Fst' ? 'T-Fst' : 'T-Snd', what: 'pairs' };
    default: return null;
  }
}

class Checker {
  convs: Conv[] = [];
  item = 0;
  patterns: FoldPattern[] = [];
  constructor(readonly corner: Corner = LP) {}

  /** Why the corner has no rule (s1, s2), or null if it has it. */
  private noRule(s1: SortName, s2: SortName): string | null {
    if (this.corner.typeInType || (s1 === 'Type' && s2 === 'Type')) return null;
    const r = RULES[`${s1},${s2}`];
    if (this.corner[r.key]) return null;
    return `${r.what} needs the rule (${s1}, ${s2}), which ${this.corner.name} doesn't have (${cornersWith(r.key)} do)`;
  }

  /** Is A a large type, one whose elements are types (A is Type, or a kind)? */
  private large(ctx: Ctx, A: DTerm): boolean {
    if (this.corner.typeInType) return false;
    if (A.tag === 'Sort') return true;
    return this.quietly(() => this.sortOf(ctx, A).sort) === 'Kind';
  }

  /** Run a side check whose conversions are not worth listing. */
  private quietly<T>(f: () => T): T {
    const n = this.convs.length;
    try { return f(); } finally { this.convs.length = n; }
  }

  /** Large elimination computes a type from a term: it needs the rule (Type, Kind). */
  private largeElim(ctx: Ctx, what: string, A: DTerm): string | null {
    if (this.corner.dep || !this.large(ctx, A)) return null;
    return `${what} computes a type from a value: ${RULES['Type,Kind'].what} needs the rule (Type, Kind), which ${this.corner.name} doesn't have (${cornersWith('dep')} do)`;
  }

  show = (t: DTerm) => printD(fold(t, this.patterns));

  /**
   * The weak head normal form of a type, with the definitions folded back inside it (Vec (succ n)
   * becomes Nat × Vec n rather than Nat × natrec n of …): convertible, and easier to read.
   */
  private head(ctx: Ctx, A: DTerm): DTerm {
    return foldInside(whnf(A, defsOf(ctx)), patternsIn(ctx, this.patterns));
  }

  /** Compare the type a term has with the type it needs. */
  private conv(ctx: Ctx, d: DDeriv, expected: DTerm): DDeriv {
    const found = d.type!;
    if (alphaEq(found, expected)) return { ...d, type: expected };
    const defs = defsOf(ctx);
    let nfFound: DTerm | null = null, nfExpected: DTerm | null = null, ok = false, error: string | undefined, eq: EqNode | undefined;
    try {
      // decided by the conversion algorithm (chapter 19), which is lazier than normalizing and knows η;
      // the normal forms are for display
      eq = convert(found, expected, defs);
      ok = eq.ok;
      nfFound = normalize(found, defs);
      nfExpected = normalize(expected, defs);
    } catch (e) {
      if (!(e instanceof NormalizeError)) throw e;
      if (!eq) error = e.message;
    }
    const c: Conv = { ctx, term: d.term, found, expected, nfFound, nfExpected, ok, item: this.item, ...(eq ? { eq } : {}) };
    this.convs.push(c);
    if (!ok && !error) {
      const tell = (T: DTerm, N: DTerm | null) => N && this.show(T) !== this.show(N) ? ` (which computes to ${this.show(N)})` : '';
      error = `${printD(d.term)} has type ${this.show(found)}${tell(found, nfFound)}, but it should have type ${this.show(expected)}${tell(expected, nfExpected)}`;
    }
    return {
      ctx, term: d.term, type: ok ? expected : null, rule: 'T-Conv', side: ok ? `${this.show(found)} ≡ ${this.show(expected)}` : undefined,
      premises: [d], conv: c, ...(error ? { error } : {}),
    };
  }

  /** Make the outermost constructor of a term's type visible, by computing it (T-Conv) if needed. */
  private expose<K extends 'Pi' | 'Sigma' | 'Sort'>(ctx: Ctx, d: DDeriv, tag: K): { d: DDeriv; type: Extract<DTerm, { tag: K }> } | { d: DDeriv; type: null; whnf: DTerm } {
    const T = d.type!;
    if (T.tag === tag) return { d, type: T as Extract<DTerm, { tag: K }> };
    let w: DTerm;
    try { w = this.head(ctx, T); } catch (e) { if (e instanceof NormalizeError) return { d, type: null, whnf: T }; throw e; }
    if (w.tag !== tag) return { d, type: null, whnf: w };
    const shape = tag === 'Pi' ? 'a function type' : tag === 'Sigma' ? 'a pair type' : 'a sort';
    const c: Conv = { ctx, term: d.term, found: T, expected: w, nfFound: null, nfExpected: null, ok: true, shape, item: this.item };
    this.convs.push(c);
    return { d: { ctx, term: d.term, type: w, rule: 'T-Conv', side: `${this.show(T)} ≡ ${printD(w)}`, premises: [d], conv: c }, type: w as Extract<DTerm, { tag: K }> };
  }

  private fail(ctx: Ctx, term: DTerm, rule: string, premises: DDeriv[], error: string): DDeriv {
    return { ctx, term, type: null, rule, premises, error };
  }

  /**
   * Large elimination (chapter 20): when t applies an eliminator to its motive, and the motive
   * returns types (its body has type Kind), check it against the motive type that ends in Kind
   * rather than Type. Null when t is not such an application, or the motive returns values.
   */
  private largeMotive(ctx: Ctx, t: Extract<DTerm, { tag: 'App' }>, dom: DTerm): DDeriv | null {
    const sp = spineOf(t.fn);
    if (sp.head.tag !== 'Const' || sp.head.info.kind !== 'elim' || sp.args.length !== sp.head.info.data.params.length) return null;
    const data = sp.head.info.data;
    const small = this.quietly(() => this.check(ctx, t.arg, dom));
    if (small.type) return null;
    const sub = new Map(data.params.map((p, i) => [p.name, sp.args[i]]));
    const bigDom = substMany(motiveType(data, 'Kind'), sub);
    const big = this.quietly(() => this.check(ctx, t.arg, bigDom));
    if (!big.type) return null;
    const le = this.largeElim(ctx, `this ${data.elim}`, TYPE);
    if (le) return this.fail(ctx, t.arg, 'T-Elim', [big], le);
    return { ...this.check(ctx, t.arg, bigDom), side: 'large elimination: the motive returns types' };
  }

  /** Check a data declaration (chapter 20): its type, its constructors, positivity. Returns the context with its constants. */
  data(ctx: Ctx, it: DItem, src: DItemSrc): Ctx {
    const sig = src.data!;
    if (this.corner.pure) {
      it.formation = this.fail(ctx, src.type!, 'T-Ind', [], 'LF has no inductive types: only Type, Π, λ, application, and what the program postulates');
      return ctx;
    }
    const f = this.sortOf(ctx, src.type!);
    it.formation = f.d;
    if (!f.sort) return ctx;
    let end = sig.arity;
    while (end.tag === 'Pi') end = end.cod;
    if (!(end.tag === 'Sort' && end.sort === 'Type')) {
      it.formation = this.fail(ctx, src.type!, 'T-Ind', [f.d], `the type of ${sig.name} must end in Type: ${sig.name} is a type, or a family of types`);
      return ctx;
    }
    const D: Entry = { name: sig.name, type: src.type!, kind: 'constant' };
    let ctx2: Ctx = [...ctx, D];
    const pctx: Ctx = [...ctx2, ...sig.params.map((p) => ({ name: p.name, type: p.type, kind: 'var' as const }))];
    it.cons = [];
    let allOk = true;
    for (const [j, c] of sig.cons.entries()) {
      const full = sig.params.reduceRight((b, { name, type: A }) => pi(name, A, b), c.type);
      const cf = this.sortOf(ctx2, full);
      let formation = cf.d, error: string | null = null;
      if (cf.sort) {
        if (!c.result) error = `the constructor ${c.name} must build a ${sig.name}: its type must end in ${printD(dapp(dv(sig.name), ...sig.params.map((p) => dv(p.name))))}${sig.indices.length ? ' …' : ''}, with the parameters unchanged`;
        // each field: a value (not a type), and the type only in strictly positive positions
        let fctx = pctx;
        for (const fl of c.fields) {
          if (error) break;
          const s = this.quietly(() => this.sortOf(fctx, fl.type).sort);
          if (s === 'Kind' && !this.corner.typeInType) error = `the field ${fl.name} of ${c.name} has type ${printD(fl.type)}, a kind: a constructor can only store values, not types (a type that stores types, with large elimination, makes the logic inconsistent)`;
          if (!error && !sig.unsafe) {
            let T = fl.type;
            try { T = normalize(fl.type, defsOf(fctx), new Set(fctx.filter((e) => e.kind === 'var').map((e) => e.name))); } catch (e) { if (!(e instanceof NormalizeError)) throw e; }
            error = positivity(sig, c.name, fl.name, T);
          }
          fctx = [...fctx, { name: fl.name, type: fl.type, kind: 'var' }];
        }
      }
      if (error) formation = this.fail(ctx2, full, 'T-Con', [cf.d], error);
      const ok = !!cf.sort && !error;
      it.cons.push({ name: c.name, line: c.line, type: ok ? full : null, formation });
      if (ok) ctx2 = [...ctx2, { name: c.name, type: full, kind: 'constant' }];
      else allOk = false;
    }
    if (allOk) {
      const E = elimType(sig);
      it.elim = { name: sig.elim, type: E };
      ctx2 = [...ctx2, { name: sig.elim, type: E, kind: 'constant' }];
      it.type = src.type;
    }
    return ctx2;
  }

  /** Check that a term is a type (or a kind): its type computes to a sort. */
  sortOf(ctx: Ctx, A: DTerm): { d: DDeriv; sort: 'Type' | 'Kind' | null } {
    const d = this.synth(ctx, A);
    if (!d.type) return { d, sort: null };
    const e = this.expose(ctx, d, 'Sort');
    if (!e.type) return { d: { ...d, type: null, error: `${printD(A)} is not a type: it is a term of type ${this.show(d.type)}` }, sort: null };
    return { d: e.d, sort: e.type.sort };
  }

  /** Add a variable to a context, renaming the binder of `t` if the name is taken. */
  private bindFresh(ctx: Ctx, t: DTerm, also: DTerm[] = []): DTerm {
    const taken = new Set(ctx.map((e) => e.name));
    for (const u of also) freeVars(u, taken);
    return binderBody(t, taken);
  }

  /** In LF, a built-in construct is an error. */
  private notInLF(ctx: Ctx, t: DTerm): DDeriv | null {
    const b = this.corner.pure ? builtIn(t) : null;
    return b && this.fail(ctx, t, b.rule, [], `LF has no ${b.what}: only Type, Π, λ, application, and what the program postulates`);
  }

  synth(ctx: Ctx, t: DTerm): DDeriv {
    const no = this.notInLF(ctx, t);
    if (no) return no;
    const ok = (type: DTerm, rule: string, premises: DDeriv[] = [], side?: string): DDeriv => ({ ctx, term: t, type, rule, premises, ...(side ? { side } : {}) });
    switch (t.tag) {
      case 'Sort':
        if (t.sort === 'Kind') return this.fail(ctx, t, 'T-Type', [], 'Kind has no type');
        if (this.corner.typeInType) return ok(TYPE, 'T-Type', [], 'Type : Type');
        return ok(KIND, 'T-Type');
      case 'Var': {
        const e = lookup(ctx, t.name);
        if (!e) return this.fail(ctx, t, 'T-Var', [], `${t.name} is not defined`);
        return ok(e.type, e.kind === 'def' ? 'T-Def' : 'T-Var', [], e.kind === 'var' ? `${t.name} ∈ Γ` : e.kind === 'def' ? 'defined above' : 'postulated');
      }
      case 'Const': {
        const e = lookup(ctx, t.name);
        const what = t.info.kind === 'type' ? 'T-Ind' : t.info.kind === 'con' ? 'T-Con' : 'T-Elim';
        if (!e || e.kind !== 'constant') return this.fail(ctx, t, what, [], `${t.name} is not defined: the declaration of ${t.info.data.name} was rejected`);
        return ok(e.type, what, [], t.info.kind === 'type' ? 'declared by data' : t.info.kind === 'con' ? `a constructor of ${t.info.data.name}` : `the eliminator of ${t.info.data.name}`);
      }
      case 'Base': return ok(TYPE, 'T-Base');
      case 'Zero': return ok(NAT, 'T-Zero');
      case 'True': return ok(BOOL, 'T-True');
      case 'False': return ok(BOOL, 'T-False');
      case 'UnitV': return ok(UNIT, 'T-Unit');
      case 'Succ': {
        const a = this.check(ctx, t.arg, NAT);
        return a.type ? ok(NAT, 'T-Succ', [a]) : this.fail(ctx, t, 'T-Succ', [a], '');
      }
      case 'Pi': case 'Sigma': {
        const rule = t.tag === 'Pi' ? 'T-Pi' : 'T-Sigma';
        const u = this.bindFresh(ctx, t) as typeof t;
        const a = this.sortOf(ctx, u.dom);
        if (!a.sort) return this.fail(ctx, t, rule, [a.d], '');
        if (t.tag === 'Sigma' && a.sort === 'Kind' && !this.corner.typeInType)
          return this.fail(ctx, t, rule, [a.d], `${printD(u.dom)} is not a type of values (its type is Kind): a Σ pairs two values. A pair of a type and a value, with fst to get the type back, can't be a Type without making the logic inconsistent: encode ∃ with ∀ instead (chapter 17)`);
        const ctx2 = [...ctx, { name: u.name, type: u.dom, kind: 'var' as const }];
        const b = this.sortOf(ctx2, u.cod);
        if (!b.sort) return this.fail(ctx, t, rule, [a.d, b.d], '');
        if (t.tag === 'Sigma' && b.sort === 'Kind') return this.fail(ctx, t, rule, [a.d, b.d], `${printD(u.cod)} is not a type of values: a Σ pairs two values`);
        const no = t.tag === 'Pi' ? this.noRule(a.sort, b.sort) : null;
        if (no) return this.fail(ctx, t, rule, [a.d, b.d], `${printD(t)}: ${no}`);
        return ok(b.sort === 'Kind' ? KIND : TYPE, rule, [a.d, b.d], t.tag === 'Pi' && !this.corner.typeInType ? `(${a.sort}, ${b.sort})` : undefined);
      }
      case 'Lam': {
        if (!t.ann) return this.fail(ctx, t, 'T-Abs', [], `the type of ${t.name} is unknown: annotate it (\\${t.name}:A. …), or give the definition a type`);
        const u = this.bindFresh(ctx, t) as typeof t;
        const a = this.sortOf(ctx, u.ann!);
        if (!a.sort) return this.fail(ctx, t, 'T-Abs', [a.d], '');
        const ctx2: Ctx = [...ctx, { name: u.name, type: u.ann!, kind: 'var' }];
        const b = this.synth(ctx2, u.body);
        if (!b.type) return this.fail(ctx, t, 'T-Abs', [a.d, b], '');
        if (b.type.tag === 'Sort' && b.type.sort === 'Kind') return this.fail(ctx, t, 'T-Abs', [a.d, b], `the body ${printD(u.body)} has type Kind, and Kind has no type: a function can't return Type itself`);
        const s2 = this.quietly(() => this.sortOf(ctx2, b.type!).sort);
        const no = s2 && this.noRule(a.sort, s2);
        if (no) return this.fail(ctx, t, 'T-Abs', [a.d, b], `${printD(t)} has type ${this.show(pi(u.name, u.ann!, b.type))}: ${no}`);
        return { ctx, term: u, type: pi(u.name, u.ann!, b.type), rule: 'T-Abs', premises: [a.d, b] };
      }
      case 'App': {
        const f = this.synth(ctx, t.fn);
        if (!f.type) return this.fail(ctx, t, 'T-App', [f], '');
        const e = this.expose(ctx, f, 'Pi');
        if (!e.type) return this.fail(ctx, t, 'T-App', [f], `${printD(t.fn)} is not a function: its type is ${this.show(f.type)}`);
        const P = e.type;
        const large = this.largeMotive(ctx, t, P.dom);
        const a = large ?? this.check(ctx, t.arg, P.dom);
        if (!a.type) return this.fail(ctx, t, 'T-App', [e.d, a], '');
        const dep = occurs(P.name, P.cod);
        return ok(dep ? subst(P.cod, P.name, t.arg) : P.cod, 'T-App', [e.d, a], dep ? `[${P.name} := ${printD(t.arg)}]` : undefined);
      }
      case 'Pair': {
        const a = this.synth(ctx, t.fst);
        if (!a.type) return this.fail(ctx, t, 'T-Pair', [a], '');
        const b = this.synth(ctx, t.snd);
        if (!b.type) return this.fail(ctx, t, 'T-Pair', [a, b], '');
        return ok(sigma('_', a.type, b.type), 'T-Pair', [a, b]);
      }
      case 'Fst': case 'Snd': {
        const rule = t.tag === 'Fst' ? 'T-Fst' : 'T-Snd';
        const p = this.synth(ctx, t.arg);
        if (!p.type) return this.fail(ctx, t, rule, [p], '');
        const e = this.expose(ctx, p, 'Sigma');
        if (!e.type) return this.fail(ctx, t, rule, [p], `${printD(t.arg)} is not a pair: its type is ${this.show(p.type)}`);
        const S = e.type;
        if (t.tag === 'Fst') return ok(S.dom, rule, [e.d]);
        const dep = occurs(S.name, S.cod);
        return ok(dep ? subst(S.cod, S.name, { tag: 'Fst', arg: t.arg }) : S.cod, rule, [e.d], dep ? `[${S.name} := fst ${printD(t.arg)}]` : undefined);
      }
      case 'If': {
        const c = this.check(ctx, t.cond, BOOL);
        if (!c.type) return this.fail(ctx, t, 'T-If', [c], '');
        const a = this.synth(ctx, t.then);
        if (!a.type) return this.fail(ctx, t, 'T-If', [c, a], '');
        const b = this.check(ctx, t.else, a.type);
        if (!b.type) return this.fail(ctx, t, 'T-If', [c, a, b], '');
        const le = this.largeElim(ctx, 'this if', a.type);
        if (le) return this.fail(ctx, t, 'T-If', [c, a, b], le);
        return ok(a.type, 'T-If', [c, a, b]);
      }
      case 'NatRec': {
        const s = this.check(ctx, t.scrut, NAT);
        if (!s.type) return this.fail(ctx, t, 'T-NatRec', [s], '');
        const z = this.synth(ctx, t.zero);
        if (!z.type) return this.fail(ctx, t, 'T-NatRec', [s, z], '');
        const A = z.type;
        const u = this.bindFresh(ctx, t, [A]) as typeof t;
        const ctx2: Ctx = [...ctx, { name: u.k, type: NAT, kind: 'var' }, { name: u.r, type: A, kind: 'var' }];
        const b = this.check(ctx2, u.succ, A);
        if (!b.type) return this.fail(ctx, t, 'T-NatRec', [s, z, b], '');
        const le = this.largeElim(ctx, 'this natrec', A);
        if (le) return this.fail(ctx, t, 'T-NatRec', [s, z, b], le);
        return { ctx, term: u, type: A, rule: 'T-NatRec', premises: [s, z, b] };
      }
      case 'Absurd':
        return this.fail(ctx, t, 'T-Absurd', [], `absurd ${printD(t.arg)} can have any type, so it must be used where its type is known: give the definition a type`);
      case 'Ann': {
        const A = this.sortOf(ctx, t.type);
        if (!A.sort) return this.fail(ctx, t, 'T-Ann', [A.d], '');
        const d = this.check(ctx, t.term, t.type);
        if (!d.type) return this.fail(ctx, t, 'T-Ann', [A.d, d], '');
        return ok(t.type, 'T-Ann', [A.d, d]);
      }
    }
  }

  check(ctx: Ctx, t: DTerm, A: DTerm): DDeriv {
    const no = this.notInLF(ctx, t);
    if (no) return no;
    const ok = (rule: string, premises: DDeriv[], side?: string, term = t): DDeriv => ({ ctx, term, type: A, rule, premises, ...(side ? { side } : {}) });
    const shape = (tag: 'Pi' | 'Sigma'): Extract<DTerm, { tag: 'Pi' | 'Sigma' }> | null => {
      if (A.tag === tag) return A;
      try { const w = this.head(ctx, A); return w.tag === tag ? w : null; } catch { return null; }
    };
    switch (t.tag) {
      case 'Lam': {
        const P = shape('Pi');
        if (!P) return this.fail(ctx, t, 'T-Abs', [], `${printD(t)} is a function, but it should have type ${this.show(A)}, which is not a function type`);
        const u = this.bindFresh(ctx, t, [A]) as typeof t;
        const prem: DDeriv[] = [];
        if (u.ann) {
          const a = this.sortOf(ctx, u.ann);
          prem.push(a.d);
          if (!a.sort) return this.fail(ctx, t, 'T-Abs', prem, '');
          let same = false;
          try { same = convertible(u.ann, P.dom, defsOf(ctx)); } catch (e) { if (!(e instanceof NormalizeError)) throw e; }
          if (!same) return this.fail(ctx, t, 'T-Abs', prem, `the parameter ${u.name} is annotated with ${this.show(u.ann)}, but the type says ${this.show(P.dom)}`);
        }
        const b = this.check([...ctx, { name: u.name, type: P.dom, kind: 'var' }], u.body, subst(P.cod, P.name, dv(u.name)));
        if (!b.type) return this.fail(ctx, u, 'T-Abs', [...prem, b], '');
        return ok('T-Abs', [...prem, b], undefined, u);
      }
      case 'Pair': {
        const S = shape('Sigma');
        if (!S) break;
        const a = this.check(ctx, t.fst, S.dom);
        if (!a.type) return this.fail(ctx, t, 'T-Pair', [a], '');
        const dep = occurs(S.name, S.cod);
        const b = this.check(ctx, t.snd, dep ? subst(S.cod, S.name, t.fst) : S.cod);
        if (!b.type) return this.fail(ctx, t, 'T-Pair', [a, b], '');
        return ok('T-Pair', [a, b], dep ? `[${S.name} := ${printD(t.fst)}]` : undefined);
      }
      case 'If': {
        const c = this.check(ctx, t.cond, BOOL);
        if (!c.type) return this.fail(ctx, t, 'T-If', [c], '');
        // dependent: when the condition is a variable, each branch knows its value
        const le = this.largeElim(ctx, 'this if', A);
        if (le) return this.fail(ctx, t, 'T-If', [c], le);
        const x = this.corner.dep && t.cond.tag === 'Var' && lookup(ctx, t.cond.name)?.kind === 'var' && occurs(t.cond.name, A) ? t.cond.name : null;
        const rule = x ? 'T-IfDep' : 'T-If';
        const a = this.check(ctx, t.then, x ? subst(A, x, { tag: 'True' }) : A);
        if (!a.type) return this.fail(ctx, t, rule, [c, a], '');
        const b = this.check(ctx, t.else, x ? subst(A, x, { tag: 'False' }) : A);
        if (!b.type) return this.fail(ctx, t, rule, [c, a, b], '');
        return ok(rule, [c, a, b], x ? `motive λ${x}. ${this.show(A)}` : undefined);
      }
      case 'NatRec': {
        const s = this.check(ctx, t.scrut, NAT);
        if (!s.type) return this.fail(ctx, t, 'T-NatRec', [s], '');
        // dependent (induction): when the number is a variable n, the result type may mention it
        const le = this.largeElim(ctx, 'this natrec', A);
        if (le) return this.fail(ctx, t, 'T-NatRec', [s], le);
        const x = this.corner.dep && t.scrut.tag === 'Var' && lookup(ctx, t.scrut.name)?.kind === 'var' && occurs(t.scrut.name, A) ? t.scrut.name : null;
        const rule = x ? 'T-NatInd' : 'T-NatRec';
        const u = this.bindFresh(ctx, t, [A]) as typeof t;
        const at = (n: DTerm) => x ? subst(A, x, n) : A;
        const z = this.check(ctx, u.zero, at(ZERO));
        if (!z.type) return this.fail(ctx, u, rule, [s, z], '');
        const ctx2: Ctx = [...ctx, { name: u.k, type: NAT, kind: 'var' }, { name: u.r, type: at(dv(u.k)), kind: 'var' }];
        const b = this.check(ctx2, u.succ, at(dsucc(dv(u.k))));
        if (!b.type) return this.fail(ctx, u, rule, [s, z, b], '');
        return ok(rule, [s, z, b], x ? `motive λ${x}. ${this.show(A)}` : undefined, u);
      }
      case 'Absurd': {
        const a = this.check(ctx, t.arg, EMPTY);
        if (!a.type) return this.fail(ctx, t, 'T-Absurd', [a], '');
        return ok('T-Absurd', [a]);
      }
    }
    // no checking rule: synthesize, then compare (T-Conv when the types are written differently)
    const d = this.synth(ctx, t);
    if (!d.type) return d;
    return this.conv(ctx, d, A);
  }
}

/** Check a program, item by item, in a corner of the λ-cube (λP by default). */
export function checkPi(prog: DProgram, corner: Corner = LP): PiResult {
  const c = new Checker(corner);
  const items: DItem[] = [];
  let ctx: Ctx = [];
  const defsSoFar: { name: string; term: DTerm; type: DTerm | null }[] = [];
  for (const [i, src] of prog.items.entries()) {
    c.item = i;
    const it: DItem = { kind: src.kind, name: src.name, line: src.line, type: null, term: src.term };
    if (src.kind === 'data') {
      ctx = c.data(ctx, it, src);
      items.push(it);
      continue;
    }
    let declared: DTerm | null = null;
    if (src.type) {
      const f = c.sortOf(ctx, src.type);
      it.formation = f.d;
      if (f.sort) declared = src.type;
      else if (!firstError(f.d)) f.d.error = `${printD(src.type)} is not a type`;
    }
    if (src.kind === 'postulate') {
      it.type = declared;
    } else if (src.term) {
      if (src.type) {
        if (declared) {
          it.derivation = c.check(ctx, src.term, declared);
          if (it.derivation.type) it.type = declared;
        }
      } else {
        it.derivation = c.synth(ctx, src.term);
        it.type = it.derivation.type;
      }
    }
    items.push(it);
    // a definition that doesn't check still declares its name, if its type is known, so that the rest can be checked
    const T = it.type ?? declared;
    if (src.name && T) {
      ctx = [...ctx, src.kind === 'postulate' ? { name: src.name, type: T, kind: 'postulate' } : { name: src.name, type: T, value: it.type ? src.term! : undefined, kind: it.type ? 'def' : 'postulate' }];
      if (src.kind === 'def' && it.type) {
        defsSoFar.push({ name: src.name, term: src.term!, type: T });
        c.patterns = foldPatterns(defsSoFar);
      }
    }
  }
  return { items, convs: c.convs, ctx, patterns: c.patterns };
}

/** Parse and check; throws on a syntax error. */
export const checkPiSource = (src: string, corner: Corner = LP) => checkPi(parsePi(src), corner);

/** The main expression's normal-order trace, in the context of the program's definitions. */
export function runMain(prog: DProgram, res: PiResult, max = 3000) {
  const main = prog.items.find((i) => i.kind === 'main');
  if (!main?.term) return null;
  return trace(main.term, defsOf(res.ctx), max);
}

/** A context, as text: the variables bound by λ and the recursors (definitions are not shown). */
export function printCtx(ctx: Ctx, show: (t: DTerm) => string = printD): string {
  return ctx.filter((e) => e.kind === 'var').map((e) => `${e.name} : ${show(e.type)}`).join(', ');
}
