// Chapter 18: canonical forms in LF. The terms of a type that are β-normal and η-long: a λ for
// each Π, and inside, a constant or a variable applied to all its arguments. For a type of syntax,
// like `tm`, they are the programs of the object language; for a judgment, like `Of e t`, they are
// its derivations. That correspondence is what adequacy says.
//
// The search goes the way Twelf runs a signature as a logic program: to build a term of an atomic
// type, it tries each constant and each variable in scope whose type ends in that family, unifies
// the end of its type with the goal to find the arguments that appear there, builds the premises
// by searching again, and enumerates the arguments still unknown. Every term it returns is
// checked again by the type checker of chapter 16.
//
// The size of a term counts its constants and variables. The search is bounded by how many of
// them it chooses itself: those found by unification are free, so a large derivation whose
// pieces are all in the goal is still found quickly.

import {
  type Ctx, type DTerm, type Defs, type Entry, LF, alphaEq, checkPi, dapp, defsOf, freeVars, fresh, normalize,
  printD, substMany, whnf, type DProgram,
} from './pi';

export interface Canonical {
  term: DTerm;
  /** The number of constants and variables in it: λs don't count, since the type decides them. */
  size: number;
}
export interface CanonicalResult {
  terms: Canonical[];
  /** The search ran out of fuel before trying every term up to the size: there may be more. */
  partial: boolean;
}

const FUEL = 200_000;
class OutOfFuel extends Error {}

/** The head of an application, and its arguments. */
function spine(t: DTerm): { head: DTerm; args: DTerm[] } {
  const args: DTerm[] = [];
  while (t.tag === 'App') { args.unshift(t.arg); t = t.fn; }
  return { head: t, args };
}

/** The number of constants and variables in a term. */
export function sizeOf(t: DTerm): number {
  switch (t.tag) {
    case 'Var': return 1;
    case 'Lam': return sizeOf(t.body);
    case 'App': return sizeOf(t.fn) + sizeOf(t.arg);
    default: return 1;
  }
}

/** Solutions of the unknowns (metavariables, named ?1, ?2…) found so far. */
type State = ReadonlyMap<string, DTerm>;
const isMeta = (x: string) => x.startsWith('?');

/**
 * A term with the solved unknowns replaced by their solutions. Not capture-avoiding, on purpose:
 * an unknown created under a λ may be solved by that λ's variable.
 */
function resolve(t: DTerm, st: State): DTerm {
  if (!st.size) return t;
  switch (t.tag) {
    case 'Var': return isMeta(t.name) && st.has(t.name) ? resolve(st.get(t.name)!, st) : t;
    case 'App': return { tag: 'App', fn: resolve(t.fn, st), arg: resolve(t.arg, st) };
    case 'Lam': return { ...t, ann: t.ann && resolve(t.ann, st), body: resolve(t.body, st) };
    case 'Pi': case 'Sigma': return { ...t, dom: resolve(t.dom, st), cod: resolve(t.cod, st) };
    case 'Ann': return { tag: 'Ann', term: resolve(t.term, st), type: resolve(t.type, st) };
    default: return t;
  }
}

class Search {
  fuel = FUEL;
  private metas = 0;
  /** The local variables each unknown may mention: those in scope where it was created. */
  private scope = new Map<string, ReadonlySet<string>>();
  constructor(readonly defs: Defs) {}

  private tick() { if (--this.fuel < 0) throw new OutOfFuel(); }
  private nf(t: DTerm, st: State, bound: ReadonlySet<string>): DTerm { return normalize(resolve(t, st), this.defs, bound); }
  private binders = 0;
  /** Rename every binder of a term to a name no user can write (x#1, x#2…). */
  private freshen(t: DTerm): DTerm {
    switch (t.tag) {
      case 'App': return { tag: 'App', fn: this.freshen(t.fn), arg: this.freshen(t.arg) };
      case 'Lam': case 'Pi': {
        const n = `${t.name.replace(/#.*$/, '')}#${++this.binders}`;
        const r = (u: DTerm) => this.freshen(substMany(u, new Map([[t.name, { tag: 'Var', name: n }]])));
        return t.tag === 'Lam' ? { ...t, name: n, ann: t.ann && this.freshen(t.ann), body: r(t.body) } : { ...t, name: n, dom: this.freshen(t.dom), cod: r(t.cod) };
      }
      default: return t;
    }
  }
  private meta(locals: ReadonlySet<string>): string {
    const m = `?${++this.metas}`;
    this.scope.set(m, locals);
    return m;
  }

  /**
   * Unify two terms in normal form: find values of the unknowns that make them equal. An unknown
   * applied to arguments is left for the type checker to decide at the end (it is rare: a constant
   * whose type ends in `e v`). Returns null when they can't be made equal.
   */
  private unify(a: DTerm, b: DTerm, st: State, locals: ReadonlySet<string>, ba: Map<string, number> = new Map(), bb: Map<string, number> = new Map(), d = 0): State | null {
    // a solved unknown may make a β-redex, as in e v with e := λx. s x: compute it
    const r = (t: DTerm) => { const u = resolve(t, st); return u === t ? t : normalize(u, this.defs, locals); };
    a = r(a); b = r(b);
    if (a.tag === 'Var' && b.tag === 'Var' && a.name === b.name && isMeta(a.name)) return st;
    for (const [m, t, bt] of [[a, b, bb], [b, a, ba]] as const) {
      if (m.tag === 'Var' && isMeta(m.name)) {
        const fv = freeVars(t);
        if (fv.has(m.name)) return null;
        // no variable bound inside the terms, and none out of the unknown's scope
        const sc = this.scope.get(m.name)!;
        if ([...fv].some((x) => bt.has(x) || (locals.has(x) && !sc.has(x)))) return null;
        return new Map(st).set(m.name, t);
      }
    }
    for (const t of [a, b]) if (t.tag === 'App' && (() => { const h = spine(t).head; return h.tag === 'Var' && isMeta(h.name); })()) return st;
    if (a.tag !== b.tag) return null;
    switch (a.tag) {
      case 'Var': {
        const u = b as typeof a;
        const ia = ba.get(a.name), ib = bb.get(u.name);
        if (ia !== undefined || ib !== undefined) return ia === ib ? st : null;
        return a.name === u.name ? st : null;
      }
      case 'Sort': return a.sort === (b as typeof a).sort ? st : null;
      case 'App': {
        const u = b as typeof a;
        const s1 = this.unify(a.fn, u.fn, st, locals, ba, bb, d);
        return s1 && this.unify(a.arg, u.arg, s1, locals, ba, bb, d);
      }
      case 'Lam': {
        const u = b as typeof a;
        return this.unify(a.body, u.body, st, locals, new Map(ba).set(a.name, d), new Map(bb).set(u.name, d), d + 1);
      }
      case 'Pi': {
        const u = b as typeof a;
        const s1 = this.unify(a.dom, u.dom, st, locals, ba, bb, d);
        return s1 && this.unify(a.cod, u.cod, s1, locals, new Map(ba).set(a.name, d), new Map(bb).set(u.name, d), d + 1);
      }
      default: return alphaEq(a, b) ? st : null;
    }
  }

  /**
   * The canonical terms of type A (which may mention unknowns) in the context, using at most
   * `budget` constants and variables chosen by search; with the solutions found on the way.
   */
  *terms(ctx: Ctx, A: DTerm, budget: number, st: State): Generator<{ term: DTerm; st: State; cost: number }> {
    this.tick();
    if (budget <= 0) return;
    const locals = new Set(ctx.filter((e) => e.kind === 'var').map((e) => e.name));
    const bound = locals;
    const W = whnf(resolve(A, st), this.defs, bound);
    if (W.tag === 'Pi') {
      // η-long: a function is a λ, whatever its body
      // name an unnamed variable x if it stands for syntax (its type is a plain type, like tm), d if for a derivation
      const name = W.name.replace(/#.*$/, '');
      const base = name !== '_' ? name : W.dom.tag === 'App' ? 'd' : 'x';
      const x = fresh(base, new Set([...ctx.map((e) => e.name), ...freeVars(W)]));
      const cod = x === W.name ? W.cod : substMany(W.cod, new Map([[W.name, { tag: 'Var', name: x }]]));
      for (const b of this.terms([...ctx, { name: x, type: W.dom, kind: 'var' }], cod, budget, st))
        yield { ...b, term: { tag: 'Lam', name: x, ann: null, body: b.term } };
      return;
    }
    const goal = this.nf(W, st, bound);
    const family = spine(goal).head;
    if (family.tag === 'Var' && isMeta(family.name)) return;
    // the heads: variables first (innermost first), then the postulated constants
    const heads = [...ctx].reverse().filter((e, i, all) => e.kind !== 'def' && all.findIndex((o) => o.name === e.name) === i);
    for (const h of heads) {
      // the binders of a constant's type get names of their own, so that no solution is captured
      let T = this.freshen(this.nf(h.type, st, bound));
      // the parameters become unknowns
      const params: { name: string; type: DTerm }[] = [];
      while (T.tag === 'Pi') {
        const m = this.meta(locals);
        params.push({ name: m, type: T.dom });
        T = substMany(T.cod, new Map([[T.name, { tag: 'Var', name: m }]]));
      }
      const fam = spine(T).head;
      if (fam.tag !== family.tag || (fam.tag === 'Var' && family.tag === 'Var' && fam.name !== family.name)) continue;
      const st1 = this.unify(T, goal, st, locals);
      if (!st1) continue;
      // the premises: the parameters that no later type mentions. The others (indices, like the
      // types t1 and t2 of a rule) are found by unification, or enumerated at the end if not.
      const premise = params.map((p, i) => !freeVars(T).has(p.name) && !params.slice(i + 1).some((q) => freeVars(q.type).has(p.name)));
      yield* this.premises(ctx, h, params, premise, 0, st1, budget - 1, 1, locals);
    }
  }

  private *premises(ctx: Ctx, h: Entry, params: { name: string; type: DTerm }[], premise: boolean[], i: number, st: State, budget: number, cost: number, locals: ReadonlySet<string>): Generator<{ term: DTerm; st: State; cost: number }> {
    this.tick();
    if (i < params.length) {
      const p = params[i];
      if (!premise[i]) { yield* this.premises(ctx, h, params, premise, i + 1, st, budget, cost, locals); return; }
      for (const a of this.terms(ctx, p.type, budget, st)) {
        const st2 = new Map(a.st).set(p.name, a.term);
        yield* this.premises(ctx, h, params, premise, i + 1, st2, budget - a.cost, cost + a.cost, locals);
      }
      return;
    }
    // the indices no premise determined: enumerate them
    const open = params.find((p) => !resolveDone(p.name, st));
    if (open) {
      for (const a of this.terms(ctx, open.type, budget, st)) {
        const st2 = this.unify({ tag: 'Var', name: open.name }, a.term, a.st, locals);
        if (st2) yield* this.premises(ctx, h, params, premise, i, st2, budget - a.cost, cost + a.cost, locals);
      }
      return;
    }
    yield { term: dapp({ tag: 'Var', name: h.name }, ...params.map((p) => ({ tag: 'Var', name: p.name }) as DTerm)), st, cost };
  }
}

const resolveDone = (m: string, st: State) => st.has(m) && ![...freeVars(resolve({ tag: 'Var', name: m }, st))].some(isMeta);

/**
 * The canonical terms of type A, in the context of a checked program, with at most `maxSize`
 * constants and variables each: smallest first, at most `limit` of them.
 */
export function canonicalForms(ctx: Ctx, A: DTerm, maxSize: number, limit = 50): CanonicalResult {
  const defs = defsOf(ctx);
  const s = new Search(defs);
  const seen = new Map<string, Canonical>();
  let partial = false;
  // iterative deepening: small budgets first, so that a search that runs out of fuel has found the small terms
  try {
    for (let b = 1; b <= maxSize && seen.size < limit * 4; b++) {
      for (const r of s.terms(ctx, A, b, new Map())) {
        const term = normalize(resolve(r.term, r.st), defs);
        if ([...freeVars(term)].some(isMeta)) continue;
        const key = printD(term);
        const size = sizeOf(term);
        if (!seen.has(key) && size <= maxSize) seen.set(key, { term, size });
        if (seen.size >= limit * 4) { partial = true; break; }
      }
    }
  } catch (e) {
    if (!(e instanceof OutOfFuel)) throw e;
    partial = true;
  }
  // check each one again, with the type checker, in LF
  const valid = [...seen.values()].filter((c) => recheck(ctx, c.term, A));
  valid.sort((a, b) => a.size - b.size || printD(a.term).localeCompare(printD(b.term)));
  if (valid.length > limit) partial = true;
  return { terms: valid.slice(0, limit), partial };
}

/** Check a term against a type, in a program that postulates the context. */
function recheck(ctx: Ctx, t: DTerm, A: DTerm): boolean {
  const items: DProgram['items'] = ctx.map((e, i) => e.kind === 'def' && e.value
    ? { kind: 'def', name: e.name, type: e.type, term: e.value, line: i + 1 }
    : { kind: 'postulate', name: e.name, type: e.type, term: null, line: i + 1 });
  items.push({ kind: 'def', name: 'it#', type: A, term: t, line: items.length + 1 });
  // λP rather than LF: the program around may use what LF lacks; the search itself never does
  const r = checkPi({ items }, { ...LF, pure: false });
  return !!r.items.at(-1)!.type;
}
