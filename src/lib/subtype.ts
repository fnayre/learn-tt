// Subtyping (chapter 13): the STLC with records, Top, references and bounded quantification.
//
// - `subtype` decides S <: T and builds its derivation, algorithmically: there is no
//   transitivity rule, and reflexivity is only used on identical types. Records combine
//   width, depth and permutation in one rule; references are invariant; ∀X <: B. T is
//   compared with the "kernel" rule (equal bounds) or, optionally, the "full" rule of F<:,
//   which compares bounds contravariantly and can loop forever (the search gives up).
// - `join` and `meet`: the least common supertype and greatest common subtype, for `if`.
// - `deriveSub`: type checking, as a derivation tree in the declarative style. The checker
//   is algorithmic, but wherever it uses subtyping (an argument passed to a function, the
//   branches of an if, a variable promoted to its bound) the derivation shows a T-Sub node.

import type { Bugs } from './bugs';
import { NO_BUGS } from './bugs';
import type { Program } from './parser';
import { printType } from './print';
import { type Term, type Type, Bool, Nat, STAR, Top, Unit, arrow, children as childrenOf, freshTypeName, toSub, ftvType, substTy, substTyInTerm, tvar, typeEq, withChildren as withKids } from './syntax';
import type { Ctx, Derivation, Globals, ItemResult } from './typecheck';

const show = (T: Type) => printType(T);

/** A derivation of Γ ⊢ S <: T. */
export interface SubDerivation {
  /** S-Refl, S-Top, S-TVar, S-Arrow, S-Rcd, S-Ref, S-All */
  rule: string;
  ctx: Ctx;
  sub: Type;
  sup: Type;
  /** true: S <: T; false: it fails here or in a premise; null: the search gave up. */
  ok: boolean | null;
  premises: SubDerivation[];
  side?: string;
  error?: string;
  /** Chapter 14: the same tree shape for an equivalence S ≡ T of recursive types. */
  rel?: '≡';
}

export interface SubOptions {
  bugs?: Bugs;
  /** Compare ∀ types with the full F<: rule (contravariant bounds) instead of the kernel rule. */
  full?: boolean;
  /** How many rules the search may apply before giving up. */
  budget?: number;
}

/** The bound of the type variable X in Γ: the last entry X <: B (Top when unbounded); undefined if X is not in Γ. */
export function boundOf(X: string, ctx: Ctx): Type | undefined {
  for (let i = ctx.length - 1; i >= 0; i--) {
    const [x, T] = ctx[i];
    if (x === X && T.tag === 'Kind') return T.bound ?? Top;
  }
  return undefined;
}

/** The context entry of a type variable with a bound. */
export const boundEntry = (bound?: Type): Type => bound && bound.tag !== 'Top' ? { tag: 'Kind', kind: STAR, bound } : { tag: 'Kind', kind: STAR };

const typeVarsOf = (ctx: Ctx) => new Set(ctx.filter(([, T]) => T.tag === 'Kind').map(([x]) => x));

const SHAPE: Partial<Record<Type['tag'], string>> = {
  Bool: 'a boolean', Nat: 'a number', Unit: 'unit', Top: 'Top', Arrow: 'a function type', Record: 'a record type', Ref: 'a reference type', Forall: 'a polymorphic type', Var: 'a type variable',
};

/** Γ ⊢ S <: T, with its derivation. */
export function subtype(S: Type, T: Type, ctx: Ctx = [], opts: SubOptions = {}): SubDerivation {
  const bugs = opts.bugs ?? NO_BUGS;
  const fuel = { n: opts.budget ?? 400 };
  const go = (S: Type, T: Type, ctx: Ctx, depth: number): SubDerivation => {
    const node = (rule: string, ok: boolean | null, premises: SubDerivation[] = [], extra: Partial<SubDerivation> = {}): SubDerivation =>
      ({ rule, ctx, sub: S, sup: T, ok, premises, ...extra });
    if (--fuel.n < 0 || depth > 60) return node('…', null, [], { error: 'the search gave up: the derivation keeps growing' });
    const all = (rule: string, ps: SubDerivation[], extra: Partial<SubDerivation> = {}) =>
      node(rule, ps.some((p) => p.ok === null) ? null : ps.every((p) => p.ok), ps, extra);

    if (typeEq(S, T)) return node('S-Refl', true);
    if (T.tag === 'Top') return node('S-Top', true);
    if (S.tag === 'Var') {
      // SA-Trans-TVar: X <: T if the bound of X is a subtype of T
      const B = boundOf(S.name, ctx);
      if (!B) return node('S-TVar', false, [], { error: `the type variable ${S.name} is not in scope` });
      const p = go(B, T, ctx, depth + 1);
      return node('S-TVar', p.ok, [p], { side: `${S.name} <: ${show(B)} ∈ Γ`, ...(p.ok === false && B.tag === 'Top' ? { error: `${S.name} has no bound: all we know is ${S.name} <: Top` } : {}) });
    }
    if (S.tag === 'Arrow' && T.tag === 'Arrow') {
      const res = go(S.to, T.to, ctx, depth + 1);
      if (bugs.has('arrow-invariant')) {
        return all('S-Arrow', [go(T.from, S.from, ctx, depth + 1), go(S.from, T.from, ctx, depth + 1), res]);
      }
      if (bugs.has('arrow-bivariant')) {
        const contra = go(T.from, S.from, ctx, depth + 1);
        const arg = contra.ok ? contra : go(S.from, T.from, ctx, depth + 1);
        return all('S-Arrow', [arg, res]);
      }
      return all('S-Arrow', [go(T.from, S.from, ctx, depth + 1), res]);
    }
    if (S.tag === 'Record' && T.tag === 'Record') {
      const ps: SubDerivation[] = [];
      for (const f of T.fields) {
        const g = S.fields.find((g) => g.label === f.label);
        if (!g) {
          if (bugs.has('rcd-missing')) continue;
          return node('S-Rcd', false, ps, { error: `${show(S)} has no field ${f.label}, which ${show(T)} requires` });
        }
        ps.push(go(g.type, f.type, ctx, depth + 1));
      }
      return all('S-Rcd', ps, { side: ps.length ? undefined : 'no fields to compare' });
    }
    if (S.tag === 'Ref' && T.tag === 'Ref') {
      if (bugs.has('ref-covariant')) return all('S-Ref', [go(S.arg, T.arg, ctx, depth + 1)]);
      return all('S-Ref', [go(S.arg, T.arg, ctx, depth + 1), go(T.arg, S.arg, ctx, depth + 1)]);
    }
    if (S.tag === 'Forall' && T.tag === 'Forall') {
      const BS = S.bound ?? Top, BT = T.bound ?? Top;
      // compare the bodies with a common name for the variable, fresh for the context
      let X = S.name;
      const used = new Set([...typeVarsOf(ctx), ...ftvType(S), ...ftvType(T)]);
      if (used.has(X) || (X !== T.name && ftvType(T.body).has(X))) X = freshTypeName(X, new Set([...used, T.name]));
      const SB = X === S.name ? S.body : substTy(S.body, S.name, tvar(X));
      const TB = X === T.name ? T.body : substTy(T.body, T.name, tvar(X));
      if (opts.full) {
        const pb = go(BT, BS, ctx, depth + 1);
        if (pb.ok === false) return node('S-All', false, [pb]);
        return all('S-All', [pb, go(SB, TB, [...ctx, [X, boundEntry(BT)]], depth + 1)]);
      }
      if (!typeEq(BS, BT)) return node('S-All', false, [], { error: `the bounds differ, ${show(BS)} and ${show(BT)}: the kernel rule needs the same bound on both sides` });
      return all('S-All', [go(SB, TB, [...ctx, [X, boundEntry(BS)]], depth + 1)], { side: `same bound ${show(BS)}` });
    }
    const why = S.tag === 'Top' ? `Top is a subtype of nothing but itself`
      : S.tag === T.tag ? `${show(S)} and ${show(T)} are different types`
      : `${SHAPE[S.tag] ?? show(S)} is never a subtype of ${SHAPE[T.tag] ?? show(T)}`;
    return node('—', false, [], { error: `${show(S)} is not a subtype of ${show(T)}: ${why}` });
  };
  return go(S, T, ctx, 0);
}

export const isSubtype = (S: Type, T: Type, ctx: Ctx = [], opts: SubOptions = {}) => subtype(S, T, ctx, opts).ok === true;

/** The first failing node of a subtyping derivation (premises first). */
export function firstSubError(d: SubDerivation): SubDerivation | null {
  for (const p of d.premises) { const e = firstSubError(p); if (e) return e; }
  return d.ok !== true && (d.error || !d.premises.length) ? d : null;
}

// ---------- joins and meets ----------

/** The join S ∨ T: the least type that both are subtypes of. Always exists (at worst, Top). */
export function join(S: Type, T: Type, ctx: Ctx = [], opts: SubOptions = {}): Type {
  if (isSubtype(S, T, ctx, opts)) return T;
  if (isSubtype(T, S, ctx, opts)) return S;
  if (S.tag === 'Var') { const B = boundOf(S.name, ctx); return B ? join(B, T, ctx, opts) : Top; }
  if (T.tag === 'Var') { const B = boundOf(T.name, ctx); return B ? join(S, B, ctx, opts) : Top; }
  if (S.tag === 'Record' && T.tag === 'Record') {
    // the fields both have, each with the join of its two types
    return { tag: 'Record', fields: S.fields.flatMap((f) => { const g = T.fields.find((g) => g.label === f.label); return g ? [{ label: f.label, type: join(f.type, g.type, ctx, opts) }] : []; }) };
  }
  if (S.tag === 'Arrow' && T.tag === 'Arrow') {
    const m = meet(S.from, T.from, ctx, opts);
    return m ? arrow(m, join(S.to, T.to, ctx, opts)) : Top;
  }
  return Top;
}

/** The meet S ∧ T: the greatest type that is a subtype of both, or null if there is none. */
export function meet(S: Type, T: Type, ctx: Ctx = [], opts: SubOptions = {}): Type | null {
  if (isSubtype(S, T, ctx, opts)) return S;
  if (isSubtype(T, S, ctx, opts)) return T;
  if (S.tag === 'Record' && T.tag === 'Record') {
    // every field of either, with the meet of the types of the fields they share
    const fields: { label: string; type: Type }[] = [];
    for (const f of S.fields) {
      const g = T.fields.find((g) => g.label === f.label);
      const m = g ? meet(f.type, g.type, ctx, opts) : f.type;
      if (!m) return null;
      fields.push({ label: f.label, type: m });
    }
    for (const g of T.fields) if (!S.fields.some((f) => f.label === g.label)) fields.push(g);
    return { tag: 'Record', fields };
  }
  if (S.tag === 'Arrow' && T.tag === 'Arrow') {
    const m = meet(S.to, T.to, ctx, opts);
    return m && arrow(join(S.from, T.from, ctx, opts), m);
  }
  return null;
}

// ---------- type checking ----------

export interface SubCheckOptions {
  bugs?: Bugs;
}

/** Build the derivation of Γ ⊢ t : T, with subsumption. */
export function deriveSub(t: Term, ctx: Ctx = [], globals: Globals = new Map(), opts: SubCheckOptions = {}): Derivation {
  const bugs = opts.bugs ?? NO_BUGS;
  const sopts: SubOptions = { bugs };
  const go = (t: Term, ctx: Ctx): Derivation => {
    const node = (rule: string, type: Type | null, premises: Derivation[] = [], extra: Partial<Derivation> = {}): Derivation =>
      ({ rule, ctx, term: t, type, premises, ...extra });
    const fail = (rule: string, error: string, premises: Derivation[] = [], extra: Partial<Derivation> = {}) => node(rule, null, premises, { error, ...extra });
    /** A type annotation's variables must be in scope. */
    const scope = (T: Type): string | null => {
      const vs = typeVarsOf(ctx);
      for (const x of ftvType(T)) if (!vs.has(x)) return `the type variable ${x} is not in scope: bind it with ΛX. … or ∀X. …`;
      return null;
    };
    /**
     * Use a premise at the type T: if its type S is not T, by subsumption (T-Sub), when S <: T.
     * Returns the premise to use, or the failed subtyping derivation.
     */
    const fit = (p: Derivation, T: Type): { ok: true; p: Derivation } | { ok: false; d: SubDerivation } => {
      const S = p.type!;
      if (typeEq(S, T)) return { ok: true, p };
      const d = subtype(S, T, ctx, sopts);
      if (d.ok !== true) return { ok: false, d };
      return { ok: true, p: { rule: 'T-Sub', ctx, term: p.term, type: T, premises: [p], subs: [d] } };
    };
    /** Promote a premise whose type is a type variable to the variable's bound, until it is not one (exposure). */
    const expose = (p: Derivation): Derivation => {
      let T = p.type!;
      const seen = new Set<string>();
      while (T.tag === 'Var' && !seen.has(T.name)) {
        seen.add(T.name);
        const B = boundOf(T.name, ctx);
        if (!B) break;
        T = B;
      }
      if (T === p.type) return p;
      const f = fit(p, T);
      return f.ok ? f.p : p;
    };
    const subErr = (d: SubDerivation) => firstSubError(d)?.error ?? `${show(d.sub)} is not a subtype of ${show(d.sup)}`;

    switch (t.tag) {
      case 'True': return node('T-True', Bool);
      case 'False': return node('T-False', Bool);
      case 'Zero': return node('T-Zero', Nat);
      case 'Unit': return node('T-Unit', Unit);

      case 'Succ': case 'Pred': case 'IsZero': {
        const rule = t.tag === 'Succ' ? 'T-Succ' : t.tag === 'Pred' ? 'T-Pred' : 'T-IsZero';
        const p = go(t.arg, ctx);
        if (!p.type) return node(rule, null, [p]);
        const f = fit(p, Nat);
        const kw = t.tag === 'Succ' ? 'succ' : t.tag === 'Pred' ? 'pred' : 'iszero';
        if (!f.ok) return fail(rule, `the argument of ${kw} has type ${show(p.type)}, which is not a subtype of Nat`, [p], { subs: [f.d] });
        return node(rule, t.tag === 'IsZero' ? Bool : Nat, [f.p]);
      }

      case 'If': {
        const ps = [go(t.cond, ctx), go(t.then, ctx), go(t.else, ctx)];
        if (ps.some((p) => !p.type)) return node('T-If', null, ps);
        const c = fit(ps[0], Bool);
        if (!c.ok) return fail('T-If', `the condition has type ${show(ps[0].type!)}, but must be Bool`, ps, { subs: [c.d] });
        const A = ps[1].type!, B = ps[2].type!;
        const J = bugs.has('if-top') && !typeEq(A, B) ? Top : join(A, B, ctx, sopts);
        const a = fit(ps[1], J), b = fit(ps[2], J);
        if (!a.ok || !b.ok) return fail('T-If', `the branches have types ${show(A)} and ${show(B)}, with no common supertype`, ps);
        return node('T-If', J, [c.p, a.p, b.p], typeEq(A, B) ? {} : { side: `${show(A)} ∨ ${show(B)} = ${show(J)}` });
      }

      case 'Var': {
        for (let i = ctx.length - 1; i >= 0; i--) {
          if (ctx[i][0] === t.name && ctx[i][1].tag !== 'Kind') return node('T-Var', ctx[i][1], [], { side: `${t.name}:${show(ctx[i][1])} ∈ Γ` });
        }
        if (globals.has(t.name)) {
          const ty = globals.get(t.name)!;
          if (!ty) return fail('T-Var', `${t.name} has no type: its definition has an error`);
          return node('T-Var', ty, [], { side: `${t.name}:${show(ty)} is defined above` });
        }
        return fail('T-Var', `${t.name} is not in the context`);
      }

      case 'Lam': {
        if (!t.ann) return fail('T-Abs', `the parameter ${t.param} has no type annotation (write λ${t.param}:T. …)`);
        const x = scope(t.ann);
        if (x) return fail('T-Abs', x);
        const p = go(t.body, [...ctx, [t.param, t.ann]]);
        return node('T-Abs', p.type && arrow(t.ann, p.type), [p]);
      }

      case 'App': {
        const ps = [go(t.fn, ctx), go(t.arg, ctx)];
        if (!ps[0].type) return node('T-App', null, ps);
        const f = expose(ps[0]), F = f.type!;
        if (F.tag === 'Forall') return fail('T-App', `this has the polymorphic type ${show(F)}: apply it to a type first, t [T], then to a value`, ps);
        if (F.tag !== 'Arrow') return fail('T-App', `this applies something of type ${show(ps[0].type)}, which is not a function`, ps);
        if (!ps[1].type) return node('T-App', null, [f, ps[1]]);
        const a = fit(ps[1], F.from);
        if (!a.ok) return fail('T-App', `the function expects an argument of type ${show(F.from)}, but the argument has type ${show(ps[1].type)}, which is not a subtype: ${subErr(a.d)}`, [f, ps[1]], { subs: [a.d] });
        return node('T-App', F.to, [f, a.p]);
      }

      case 'Record': {
        const ps = t.fields.map((f) => go(f.term, ctx));
        if (ps.some((p) => !p.type)) return node('T-Rcd', null, ps);
        return node('T-Rcd', { tag: 'Record', fields: t.fields.map((f, i) => ({ label: f.label, type: ps[i].type! })) }, ps);
      }

      case 'Proj': {
        const p0 = go(t.arg, ctx);
        if (!p0.type) return node('T-Proj', null, [p0]);
        const p = expose(p0), R = p.type!;
        if (R.tag !== 'Record') return fail('T-Proj', `.${t.label} needs a record, but this has type ${show(p0.type)}`, [p]);
        const f = R.fields.find((f) => f.label === t.label);
        if (!f) return fail('T-Proj', `the record type ${show(R)} has no field ${t.label}`, [p]);
        return node('T-Proj', f.type, [p]);
      }

      case 'Let': {
        const p1 = go(t.value, ctx);
        if (!p1.type) return node('T-Let', null, [p1]);
        const p2 = go(t.body, [...ctx, [t.name, p1.type]]);
        return node('T-Let', p2.type, [p1, p2]);
      }

      case 'Fix': {
        const p = go(t.arg, ctx);
        if (!p.type) return node('T-Fix', null, [p]);
        const F = p.type;
        if (F.tag !== 'Arrow') return fail('T-Fix', `fix needs a function, but its argument has type ${show(F)}`, [p]);
        const f = fit(p, arrow(F.from, F.from));
        if (!f.ok) return fail('T-Fix', `fix needs a function from a type to itself, T → T (or to a subtype of T), but its argument has type ${show(F)}`, [p], { subs: [f.d] });
        return node('T-Fix', F.from, [f.p]);
      }

      case 'Ascribe': {
        const x = scope(t.ann);
        const p = go(t.arg, ctx);
        if (x) return fail('T-Ascribe', x, [p]);
        if (!p.type) return node('T-Ascribe', null, [p]);
        const f = fit(p, t.ann);
        if (!f.ok) return fail('T-Ascribe', `this has type ${show(p.type)}, which is not a subtype of ${show(t.ann)}: ${subErr(f.d)}`, [p], { subs: [f.d] });
        return node('T-Ascribe', t.ann, [f.p]);
      }

      case 'Ref': {
        const p = go(t.arg, ctx);
        return node('T-Ref', p.type && { tag: 'Ref', arg: p.type }, [p]);
      }

      case 'Deref': {
        const p0 = go(t.arg, ctx);
        if (!p0.type) return node('T-Deref', null, [p0]);
        const p = expose(p0), R = p.type!;
        if (R.tag !== 'Ref') return fail('T-Deref', `! reads a reference, but this has type ${show(p0.type)}`, [p]);
        return node('T-Deref', R.arg, [p]);
      }

      case 'Assign': {
        const ps = [go(t.target, ctx), go(t.value, ctx)];
        if (!ps[0].type) return node('T-Assign', null, ps);
        const r = expose(ps[0]), R = r.type!;
        if (R.tag !== 'Ref') return fail('T-Assign', `:= writes to a reference, but this has type ${show(ps[0].type)}`, ps);
        if (!ps[1].type) return node('T-Assign', null, [r, ps[1]]);
        const v = fit(ps[1], R.arg);
        if (!v.ok) return fail('T-Assign', `the cell holds a ${show(R.arg)}, but the new value has type ${show(ps[1].type)}, which is not a subtype`, [r, ps[1]], { subs: [v.d] });
        return node('T-Assign', Unit, [r, v.p]);
      }

      case 'Loc':
        if (!t.ann) return fail('T-Loc', `the location l${toSub(t.n)} has no type`);
        return node('T-Loc', { tag: 'Ref', arg: t.ann }, [], { side: `Σ(l${toSub(t.n)}) = ${show(t.ann)}` });

      case 'TAbs': {
        const x = t.bound ? scope(t.bound) : null;
        if (x) return fail('T-TAbs', x);
        // If X is already a type variable in scope, rename it first: X in the context means the outer X.
        let { param, body } = t;
        if (typeVarsOf(ctx).has(param)) {
          const used = new Set([...typeVarsOf(ctx), ...JSON.stringify(body).match(/[A-Z][A-Za-z0-9_']*[₀-₉]*/g) ?? []]);
          const Y = freshTypeName(param, used);
          body = substTyInTerm(body, param, tvar(Y));
          param = Y;
        }
        const p = go(body, [...ctx, [param, boundEntry(t.bound)]]);
        const all: Type | null = p.type && (t.bound ? { tag: 'Forall', name: param, bound: t.bound, body: p.type } : { tag: 'Forall', name: param, body: p.type });
        return node('T-TAbs', all, [p], param !== t.param ? { side: `${t.param} renamed to ${param}` } : {});
      }

      case 'TApp': {
        const p0 = go(t.fn, ctx);
        if (!p0.type) return node('T-TApp', null, [p0]);
        const x = scope(t.arg);
        if (x) return fail('T-TApp', x, [p0]);
        const p = expose(p0), A = p.type!;
        if (A.tag !== 'Forall') return fail('T-TApp', `this applies to a type something of type ${show(p0.type)}, which is not polymorphic (a ∀ type)`, [p]);
        const B = A.bound ?? Top;
        if (B.tag !== 'Top' && !bugs.has('tapp-unbounded')) {
          const d = subtype(t.arg, B, ctx, sopts);
          if (d.ok !== true) return fail('T-TApp', `${show(A)} is for every ${A.name} <: ${show(B)}, but ${show(t.arg)} is not a subtype of ${show(B)}: ${subErr(d)}`, [p], { subs: [d] });
          return node('T-TApp', substTy(A.body, A.name, t.arg), [p], { subs: [d] });
        }
        return node('T-TApp', substTy(A.body, A.name, t.arg), [p]);
      }

      default:
        return fail('—', `this construct is not part of this language`);
    }
  };
  return go(t, ctx);
}

export function typeOfSub(t: Term, ctx: Ctx = [], globals: Globals = new Map(), opts: SubCheckOptions = {}): Type | null {
  return deriveSub(t, ctx, globals, opts).type;
}

/** Type-check every item of a program, in order, with subtyping. */
export function checkProgramSub(prog: Program, opts: SubCheckOptions = {}): ItemResult[] {
  const globals = new Map<string, Type | null>();
  const out: ItemResult[] = [];
  for (const d of prog.defs) {
    const derivation = deriveSub(d.term, [], globals, opts);
    globals.set(d.name, derivation.type);
    out.push({ name: d.name, line: d.line, derivation, type: derivation.type });
  }
  if (prog.main) {
    const derivation = deriveSub(prog.main.term, [], globals, opts);
    out.push({ name: null, line: prog.main.line, derivation, type: derivation.type });
  }
  return out;
}

/** Every use of subsumption in a derivation: T-Sub nodes, and the bound checks of T-TApp. */
export function subsumptions(d: Derivation, out: { term: Term; d: SubDerivation }[] = []): { term: Term; d: SubDerivation }[] {
  for (const p of d.premises) subsumptions(p, out);
  for (const s of d.subs ?? []) out.push({ term: d.term, d: s });
  return out;
}

/**
 * Fill in the type of each new cell, `ref t`, from the derivations: evaluation then makes locations
 * that know their type (the store typing Σ), so the terms of a run can be type-checked.
 */
export function annotateRefs(prog: Program, checked: readonly ItemResult[]): Program {
  const types = new Map<Term, Type>();
  const collect = (d: Derivation) => {
    if (d.term.tag === 'Ref' && d.type?.tag === 'Ref' && d.rule === 'T-Ref') types.set(d.term, d.type.arg);
    d.premises.forEach(collect);
  };
  checked.forEach((it) => collect(it.derivation));
  const go = (t: Term): Term => {
    const kids = childrenOf(t).map(go);
    const u = withKids(t, kids);
    const T = types.get(t);
    return t.tag === 'Ref' && T ? { ...(u as typeof t), ann: T } : u;
  };
  return { ...prog, defs: prog.defs.map((d) => ({ ...d, term: go(d.term) })), main: prog.main && { ...prog.main, term: go(prog.main.term) } };
}
