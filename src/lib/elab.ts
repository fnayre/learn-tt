// Chapter 22: metavariables and unification, the engine of a proof assistant.
//
// A hole _ in a program, an implicit argument left out, or a goal ? becomes a *metavariable*: an
// unknown term, written ?1, ?2… (or ?name for a goal ?name), with the context it was made in and the
// type it must have. Metavariables are variables whose names users can't write; a solved one is a
// definition, which computing unfolds like any other.
//
// Unification compares two types the way the conversion algorithm of chapter 19 does (compute to
// weak head normal form, compare the heads, recurse), with one more case: when one side is an
// unknown, it can be *solved*. The solvable case is Miller's pattern fragment: a metavariable
// applied to distinct variables, ?P y e ≡ T, whose only solution that can be found without
// guessing is ?P := λy e. T. Anything else that involves an unknown (?P x (refl A x) ≡ T, or
// natrec ?n of … ≡ 3) is *stuck*: the checker puts it aside, and tries it again once more unknowns
// are solved.

import { type Ctx, type DTerm, type Defs, NormalizeError, alphaEq, children, freeVars, fresh, subst, whnf, withChildren } from './pi';
import { neutralHead } from './nbe';
import { constArity, spineOf } from './inductive';

/** implicit: an implicit argument left out; hole: a _; goal: a ? or ?name; arg: an argument waiting to be checked. */
export type MetaKind = 'implicit' | 'hole' | 'goal' | 'arg';

export interface Meta {
  /** Its name as a variable: ?1, ?2…, or ?name for a named goal. */
  name: string;
  kind: MetaKind;
  /** What it stands for, in words: "the implicit argument A of cong", "_"… */
  label: string;
  /** The context it was made in: its solution may use these variables, and no others. */
  ctx: Ctx;
  type: DTerm;
  /** The item of the program it belongs to. */
  item: number;
  solution?: DTerm;
  /** The equation that solved it, as it was when it was solved. */
  solvedBy?: { left: DTerm; right: DTerm };
  /** The comparison of two types that this equation came from, when it is larger. */
  solvedIn?: { left: DTerm; right: DTerm };
  /** In which order the metavariables were solved. */
  order?: number;
}

export type UnifyResult = 'ok' | 'fail' | 'stuck';

export const isMetaName = (x: string) => x.startsWith('?');

export class Metas {
  readonly metas = new Map<string, Meta>();
  readonly solutions = new Map<string, DTerm>();
  private count = 0;
  private solved = 0;

  /** A new metavariable, as a term. */
  fresh(ctx: Ctx, type: DTerm, kind: MetaKind, label: string, item: number, name: string | null = null): DTerm {
    let x: string;
    if (name) {
      x = `?${name}`;
      while (this.metas.has(x)) x += "'";
    } else x = `?${++this.count}`;
    this.metas.set(x, { name: x, kind, label, ctx, type, item });
    return { tag: 'Var', name: x };
  }

  unsolved(x: string): boolean { return this.metas.has(x) && !this.solutions.has(x); }

  /** Does a term mention a metavariable that isn't solved yet? */
  mentionsUnsolved(t: DTerm): boolean {
    for (const x of freeVars(this.zonk(t))) if (this.unsolved(x)) return true;
    return false;
  }

  /** The unsolved metavariables a term mentions. */
  unsolvedIn(t: DTerm): string[] {
    return [...freeVars(this.zonk(t))].filter((x) => this.unsolved(x));
  }

  /** Solutions with the solutions they mention filled in, cached until the next solution. */
  private zonked = new Map<string, DTerm>();

  private solutionOf(x: string): DTerm {
    let r = this.zonked.get(x);
    if (!r) { r = this.zonk(this.solutions.get(x)!); this.zonked.set(x, r); }
    return r;
  }

  /**
   * Replace every solved metavariable by its solution (and β-reduce where a solution is applied). A
   * solution may mention the variables of its metavariable's context; the checker keeps the binders
   * around a metavariable from reusing those names (see `instantiate` in pi.ts), so nothing is captured.
   */
  zonk(t: DTerm): DTerm {
    if (!this.solutions.size) return t;
    if (t.tag === 'Var') return this.solutions.has(t.name) ? this.solutionOf(t.name) : t;
    if (t.tag === 'App') {
      // a solved metavariable applied to arguments: substitute, then β
      const args: { arg: DTerm; implicit?: true }[] = [];
      let h: DTerm = t;
      while (h.tag === 'App') { args.unshift({ arg: h.arg, ...(h.implicit ? { implicit: h.implicit } : {}) }); h = h.fn; }
      if (h.tag === 'Var' && this.solutions.has(h.name)) {
        let f = this.solutionOf(h.name);
        let i = 0;
        while (f.tag === 'Lam' && i < args.length) { f = subst(f.body, f.name, this.zonk(args[i].arg)); i++; }
        for (; i < args.length; i++) f = { tag: 'App', fn: f, arg: this.zonk(args[i].arg), ...(args[i].implicit ? { implicit: true } : {}) };
        return f;
      }
    }
    const kids = children(t);
    return kids.length ? withChildren(t, kids.map((c) => this.zonk(c.term))) : t;
  }

  /**
   * Unify a and b: make them definitionally equal by solving metavariables. `ctx` is the context
   * both live in, and `defs` the definitions computing may unfold.
   */
  unify(ctx: Ctx, defs: Defs, a: DTerm, b: DTerm): UnifyResult {
    const d = new Map(defs);
    for (const [x, s] of this.solutions) d.set(x, s);
    // the equation as it is now, to say later which comparison solved what
    const top = { left: this.zonk(a), right: this.zonk(b) };
    const scope = new Set<string>(ctx.map((e) => e.name));
    for (const k of d.keys()) scope.add(k);
    freeVars(a, scope);
    freeVars(b, scope);
    const fuel = { n: 100_000 };
    const freshVar = (base: string): DTerm => {
      const x = fresh(isMetaName(base) ? 'x' : base, scope);
      scope.add(x);
      return { tag: 'Var', name: x };
    };

    /** A metavariable applied to arguments. */
    const flex = (t: DTerm): { meta: Meta; args: DTerm[] } | null => {
      const sp = spineOf(t);
      return sp.head.tag === 'Var' && this.unsolved(sp.head.name) ? { meta: this.metas.get(sp.head.name)!, args: sp.args } : null;
    };

    /** Is this term in weak head normal form stuck on an unsolved metavariable? */
    const blocked = (t: DTerm) => { const h = neutralHead(t); return h !== null && this.unsolved(h); };

    /** Solve ?m x1 … xn ≡ rhs, when the xs are distinct variables (a pattern). */
    const solve = (f: { meta: Meta; args: DTerm[] }, rhs: DTerm, left: DTerm): UnifyResult => {
      const names: string[] = [];
      for (const a of f.args) {
        if (a.tag !== 'Var' || isMetaName(a.name) || d.has(a.name) || names.includes(a.name)) return 'stuck';
        names.push(a.name);
      }
      const r = this.zonk(rhs);
      const fv = freeVars(r);
      if (fv.has(f.meta.name)) return 'fail';
      // the solution may only use the variables of the metavariable's context, and its arguments
      const allowed = new Set(f.meta.ctx.map((e) => e.name));
      for (const x of fv) {
        if (names.includes(x) || allowed.has(x)) continue;
        if (!isMetaName(x)) return 'stuck';
        // another unknown, made deeper inside (under binders that this one can't see): its solution
        // could mention those variables, so this equation must wait until it is solved
        const n = this.metas.get(x);
        if (n && n.ctx.some((e) => e.kind === 'var' && !allowed.has(e.name) && !names.includes(e.name))) return 'stuck';
      }
      const sol = names.reduceRight<DTerm>((body, x) => ({ tag: 'Lam', name: x, ann: null, body }), r);
      this.solutions.set(f.meta.name, sol);
      this.zonked.clear();
      d.set(f.meta.name, sol);
      f.meta.solution = sol;
      f.meta.solvedBy = { left, right: r };
      if (!(alphaEq(left, top.left) && alphaEq(r, top.right)) && !(alphaEq(left, top.right) && alphaEq(r, top.left))) f.meta.solvedIn = top;
      f.meta.order = ++this.solved;
      return 'ok';
    };

    const both = (rs: (() => UnifyResult)[]): UnifyResult => {
      let stuck = false;
      for (const r of rs) {
        const x = r();
        if (x === 'fail') return 'fail';
        if (x === 'stuck') stuck = true;
      }
      return stuck ? 'stuck' : 'ok';
    };

    const go = (a0: DTerm, b0: DTerm): UnifyResult => {
      const a = this.zonk(a0), b = this.zonk(b0);
      if (alphaEq(a, b)) return 'ok';
      const fa = flex(a), fb = flex(b);
      if (fa) { const r = solve(fa, b, a); if (r !== 'stuck') return r; }
      if (fb) { const r = solve(fb, a, b); if (r !== 'stuck') return r; }
      const wa = whnf(a, d, new Set(), fuel), wb = whnf(b, d, new Set(), fuel);
      if (!alphaEq(wa, a) || !alphaEq(wb, b)) return go(wa, wb);
      if (blocked(wa) || blocked(wb)) return 'stuck';
      return rigid(wa, wb);
    };

    const rigid = (a: DTerm, b: DTerm): UnifyResult => {
      // η, as in the conversion algorithm
      if ((a.tag === 'Lam') !== (b.tag === 'Lam')) {
        const other = a.tag === 'Lam' ? b : a;
        if (!isConstructor(other)) {
          const lam = (a.tag === 'Lam' ? a : b) as Extract<DTerm, { tag: 'Lam' }>;
          const x = freshVar(lam.name);
          const body = (t: DTerm): DTerm => t.tag === 'Lam' ? subst(t.body, t.name, x) : { tag: 'App', fn: t, arg: x };
          return go(body(a), body(b));
        }
      }
      if ((a.tag === 'Pair') !== (b.tag === 'Pair')) {
        const other = a.tag === 'Pair' ? b : a;
        if (!isConstructor(other)) {
          const proj = (t: DTerm, w: 'fst' | 'snd'): DTerm => t.tag === 'Pair' ? t[w] : { tag: w === 'fst' ? 'Fst' : 'Snd', arg: t };
          return both([() => go(proj(a, 'fst'), proj(b, 'fst')), () => go(proj(a, 'snd'), proj(b, 'snd'))]);
        }
      }
      if (a.tag !== b.tag || a.tag === 'Var' || a.tag === 'Sort' || a.tag === 'Base' || a.tag === 'Const' || a.tag === 'Hole') return 'fail';
      const ka = children(a).filter((c) => c.key !== 'ann'), kb = children(b).filter((c) => c.key !== 'ann');
      if (ka.length !== kb.length) return 'fail';
      return both(ka.map((c, i) => () => {
        if (!c.binds.length) return go(c.term, kb[i].term);
        let l = c.term, r = kb[i].term;
        c.binds.forEach((n, j) => { const x = freshVar(n); l = subst(l, n, x); r = subst(r, kb[i].binds[j], x); });
        return go(l, r);
      }));
    };

    try { return go(a, b); } catch (e) {
      if (e instanceof NormalizeError) return 'stuck';
      throw e;
    }
  }
}

/** A term in weak head normal form that is a value of its type, not a function waiting for arguments or a neutral term. */
function isConstructor(t: DTerm): boolean {
  if (['Sort', 'Base', 'Pi', 'Sigma', 'Pair', 'Zero', 'Succ', 'True', 'False', 'UnitV'].includes(t.tag)) return true;
  const sp = spineOf(t);
  return sp.head.tag === 'Const' && sp.head.info.kind !== 'elim' && sp.args.length === constArity(sp.head.info);
}
