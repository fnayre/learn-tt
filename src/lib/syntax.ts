// Terms and types shared by every language level of the course.
//
// One AST serves the arithmetic language of chapter 1, the untyped λ-calculus of
// chapter 2 and the simply typed λ-calculus of chapter 3. A language level
// (see `Level`) says which constructs a program may use.

export type Type =
  | { tag: 'Bool' }
  | { tag: 'Nat' }
  | { tag: 'Arrow'; from: Type; to: Type };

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
  | { tag: 'IsZero'; arg: Term };

/**
 * - `arith`: booleans and natural numbers only (chapter 1).
 * - `untyped`: the pure λ-calculus with top-level definitions; numerals are Church numerals (chapter 2).
 * - `stlc`: λ-terms with type annotations, booleans and naturals (chapter 3).
 */
export type Level = 'arith' | 'untyped' | 'stlc';

// ---------- constructors ----------

export const Bool: Type = { tag: 'Bool' };
export const Nat: Type = { tag: 'Nat' };
export const arrow = (from: Type, to: Type): Type => ({ tag: 'Arrow', from, to });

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

export function typeEq(a: Type, b: Type): boolean {
  if (a.tag !== b.tag) return false;
  if (a.tag === 'Arrow' && b.tag === 'Arrow') return typeEq(a.from, b.from) && typeEq(a.to, b.to);
  return true;
}

// ---------- traversal ----------

/** The immediate subterms, in the order used by paths. */
export function children(t: Term): Term[] {
  switch (t.tag) {
    case 'Lam': return [t.body];
    case 'App': return [t.fn, t.arg];
    case 'If': return [t.cond, t.then, t.else];
    case 'Succ': case 'Pred': case 'IsZero': return [t.arg];
    default: return [];
  }
}

/** Rebuild `t` with new immediate subterms (same order as `children`). */
export function withChildren(t: Term, kids: Term[]): Term {
  switch (t.tag) {
    case 'Lam': return { ...t, body: kids[0] };
    case 'App': return { tag: 'App', fn: kids[0], arg: kids[1] };
    case 'If': return { tag: 'If', cond: kids[0], then: kids[1], else: kids[2] };
    case 'Succ': case 'Pred': case 'IsZero': return { tag: t.tag, arg: kids[0] };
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
  switch (t.tag) {
    case 'Var': r = new Set([t.name]); break;
    case 'Lam': {
      const b = fv(t.body);
      if (b.has(t.param)) { const s = new Set(b); s.delete(t.param); r = s; } else r = b;
      break;
    }
    default: {
      const kids = children(t);
      if (kids.length === 0) r = new Set();
      else if (kids.length === 1) r = fv(kids[0]);
      else { const s = new Set<string>(); for (const c of kids) for (const x of fv(c)) s.add(x); r = s; }
    }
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
  if (t.tag === 'Lam') out.add(t.param);
  for (const c of children(t)) allNames(c, out);
  return out;
}

const SUB = '₀₁₂₃₄₅₆₇₈₉';
const toSub = (n: number) => String(n).split('').map((d) => SUB[+d]).join('');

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
  switch (t.tag) {
    case 'Var':
      return s; // t is x itself
    case 'Lam': {
      if (!fvS.has(t.param)) return { ...t, body: subst(t.body, x, s, renamings, fvS) };
      // t.param would capture a free variable of s: rename it first.
      const avoid = new Set([...fvS, ...fv(t.body), ...allNames(t.body), x]);
      const y = fresh(t.param, avoid);
      renamings.push({ from: t.param, to: y });
      const body = subst(t.body, t.param, v(y));
      return { ...t, param: y, body: subst(body, x, s, renamings, fvS) };
    }
    default:
      return withChildren(t, children(t).map((c) => subst(c, x, s, renamings, fvS)));
  }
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
      case 'Lam': {
        const bb = b as typeof a;
        if ((a.ann === null) !== (bb.ann === null)) return false;
        if (a.ann && bb.ann && !typeEq(a.ann, bb.ann)) return false;
        return go(a.body, bb.body, new Map(ea).set(a.param, depth), new Map(eb).set(bb.param, depth), depth + 1);
      }
      default: {
        const ka = children(a), kb = children(b);
        return ka.every((c, i) => go(c, kb[i], ea, eb, depth));
      }
    }
  };
  return go(a, b, new Map(), new Map(), 0);
}

/** If `t` is succ^n 0, return n. */
export function numeralValue(t: Term): number | null {
  let n = 0;
  while (t.tag === 'Succ') { t = t.arg; n++; }
  return t.tag === 'Zero' ? n : null;
}
