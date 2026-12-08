// Type checking as building a derivation tree.
//
// The checker doesn't just answer "well typed or not": it builds the derivation
// of Γ ⊢ t : T, one node per rule application. When a rule doesn't apply, the
// node that fails carries the error and its ancestors have no type.

import type { Program } from './parser';
import { foldAliases, printType } from './print';
import { type Bugs, NO_BUGS } from './bugs';
import { type Kind, type Term, type Type, Bool, Nat, STAR, Unit, arrow, freshTypeName, ftvType, kindEq, prod, substTy, substTyInTerm, tvar, typeEq } from './syntax';
import { type KCtx, type KDerivation, type TypeDefs, TypeLoop, betaNormal, equiv, firstKindError, ftvNormal, kinding, operatorHint, whnf } from './kinds';
import { printKind } from './print';
import type { SubDerivation } from './subtype';
import { contractiveError, equiRec, unfoldHead, unfoldMu } from './recursive';
import { consistent } from './consistency';

export type Ctx = readonly (readonly [string, Type])[];

/**
 * In a context, a type variable X bound by ΛX (chapter 9) is the entry [X, KIND]: read it
 * as "X is a type", X :: *. In Fω (chapter 12), a type variable can have another kind K: [X, kindEntry(K)].
 */
export const KIND: Type = { tag: 'Kind', kind: STAR };
export const kindEntry = (K: Kind = STAR): Type => K.tag === 'Star' ? KIND : { tag: 'Kind', kind: K };
const typeVarsOf = (ctx: Ctx) => new Set(ctx.filter(([, T]) => T.tag === 'Kind').map(([x]) => x));
/** The kinds of the type variables of a context. */
export const kindCtx = (ctx: Ctx): KCtx => ctx.flatMap(([x, T]) => T.tag === 'Kind' ? [[x, T.kind] as const] : []);

export interface CheckOptions {
  /** System F: every type variable in a type must be bound, by ∀ or by an enclosing Λ. */
  closedTypes?: boolean;
  /**
   * Fω (chapter 12): the program's type definitions. Types are kind-checked, compared up to
   * equivalence (≡), and unfolded when the checker needs to see their shape.
   */
  typeDefs?: TypeDefs;
  /**
   * Chapter 14: recursive types. `iso`: μX. T and its unfolding are different types, related by
   * fold and unfold. `equi`: they are equal, and types are compared as infinite trees.
   */
  recursive?: 'iso' | 'equi';
  /** Type abbreviations, folded back into the types of error messages. */
  aliases?: readonly { name: string; type: Type }[];
}

export interface Derivation {
  /** T-Var, T-Abs, T-App, T-True, … */
  rule: string;
  /** The local context (variables bound by λ). Top-level definitions are not listed. */
  ctx: Ctx;
  term: Term;
  /** null when this node, or one of its premises, failed. */
  type: Type | null;
  premises: Derivation[];
  /** Why the rule doesn't apply here. */
  error?: string;
  /** A side condition, e.g. "x:Nat ∈ Γ". */
  side?: string;
  /** Fω: the kinding premises of the rule, Γ ⊢ T :: K. */
  kinding?: KDerivation[];
  /** Fω: the type equivalences S ≡ T the rule used, between types that are not written the same. */
  conv?: [Type, Type][];
  /** Chapter 13: the subtyping premises S <: T of the rule (T-Sub, and the bound check of T-TApp). */
  subs?: SubDerivation[];
  /** How to show the context, when it holds more than types (chapter 8: type schemes). */
  ctxText?: string;
  /**
   * Chapter 15, bidirectional checking: ⇒ when the rule synthesizes the type (it is an output),
   * ⇐ when it checks the term against `goal` (an input, known before the rule runs).
   */
  mode?: '⇒' | '⇐';
  goal?: Type;
  /** Chapter 15: the fully annotated term this derivation elaborates t to. */
  elab?: Term;
}

/** Types of the top-level definitions; null for a definition that failed to type-check. */
export type Globals = ReadonlyMap<string, Type | null>;

const show = printType;

/** The type of the primitive `eq` (chapter 10): ∀X. X → X → Bool. */
export const EQ_TYPE: Type = { tag: 'Forall', name: 'X', body: arrow(tvar('X'), arrow(tvar('X'), Bool)) };

/** Build the derivation of Γ ⊢ t : T. `bugs` enables deliberately wrong rules (see bugs.ts). */
export function derive(t: Term, ctx: Ctx = [], globals: Globals = new Map(), bugs: Bugs = NO_BUGS, opts: CheckOptions = {}): Derivation {
  const defs = opts.typeDefs, rec = opts.recursive;
  const show = (T: Type) => printType(opts.aliases ? foldAliases(T, opts.aliases) : T);
  const go = (t: Term, ctx: Ctx): Derivation => {
    const kinds: KDerivation[] = [], convs: [Type, Type][] = [], eqs: SubDerivation[] = [];
    const node = (rule: string, type: Type | null, premises: Derivation[] = [], extra: Partial<Derivation> = {}): Derivation =>
      ({ rule, ctx, term: t, type, premises, ...(kinds.length ? { kinding: kinds } : {}), ...(convs.length ? { conv: convs } : {}), ...(eqs.length ? { subs: eqs } : {}), ...extra });
    const fail = (rule: string, error: string, premises: Derivation[] = []) => node(rule, null, premises, { error });
    /** An annotation's type variables must be in scope (System F). */
    const unbound = (T: Type): string | null => {
      if (!opts.closedTypes) return null;
      const scope = typeVarsOf(ctx);
      for (const x of ftvType(T)) if (!scope.has(x)) return x;
      return null;
    };
    const notInScope = (x: string) => `the type variable ${x} is not in scope: bind it with ΛX. … or ∀X. …`;
    /**
     * Fω: Γ ⊢ T :: K, recorded as a premise of the rule. Returns the error, or null.
     * Without type definitions (System F), only checks that T's variables are in scope.
     */
    const kindCheck = (T: Type, want: Kind = STAR, what?: string): string | null => {
      if (!defs) {
        const x = unbound(T);
        if (x) return rec ? `the type variable ${x} is not bound: only μX. … binds type variables` : notInScope(x);
        return rec ? contractiveError(T) : null;
      }
      const d = kinding(T, kindCtx(ctx), defs);
      kinds.push(d);
      if (!d.kind) return firstKindError(d)?.error ?? 'kind error';
      if (kindEq(d.kind, want)) return null;
      if (want.tag === 'Star') return `${show(T)} has kind ${printKind(d.kind)}: ${operatorHint(T, d.kind)}`;
      return `${what ?? 'this'} needs a type of kind ${printKind(want)}, but ${show(T)} has kind ${printKind(d.kind)}`;
    };
    /** Type equality: in Fω, equivalence ≡, recorded when the two types are written differently. */
    const eq = (a: Type, b: Type): boolean => {
      if (typeEq(a, b)) return true;
      if (rec === 'equi') {
        // chapter 14: equal as infinite trees; the derivation of S ≡ T becomes a premise
        const d = equiRec(a, b);
        eqs.push(d);
        return d.ok === true;
      }
      if (!defs || !equiv(a, b, defs)) return false;
      convs.push([a, b]);
      return true;
    };
    /** The shape of a type: in Fω, unfold definitions and reduce at the head first. */
    const hd = (T: Type): Type => {
      if (rec === 'equi' && T.tag === 'Mu') {
        const U = unfoldHead(T);
        if (U !== T) eqs.push(equiRec(T, U));
        return U;
      }
      if (!defs) return T;
      try { return whnf(T, defs); } catch (e) { if (e instanceof TypeLoop) return T; throw e; }
    };
    /** In Fω, reduce the type operators applied to arguments that substitution creates. */
    /** Chapter 14, iso-recursive types: why a μ type doesn't have the shape a rule wants. */
    const iso = (T: Type, fix = 'unfold it first, with unfold t'): string =>
      rec === 'iso' && T.tag === 'Mu' ? `. It is a recursive type, which is not the same as its unfolding ${show(unfoldMu(T))}: ${fix}` : '';
    const beta = (T: Type): Type => {
      if (!defs) return T;
      try { return betaNormal(T); } catch (e) { if (e instanceof TypeLoop) return T; throw e; }
    };

    switch (t.tag) {
      case 'True': return node('T-True', Bool);
      case 'False': return node('T-False', Bool);
      case 'Zero': return node('T-Zero', Nat);
      case 'Unit': return node('T-Unit', Unit);
      case 'PolyEq': return node('T-Eq', EQ_TYPE);

      case 'Succ': case 'Pred': case 'IsZero': {
        const rule = t.tag === 'Succ' ? 'T-Succ' : t.tag === 'Pred' ? 'T-Pred' : 'T-IsZero';
        const p = go(t.arg, ctx);
        if (!p.type) return node(rule, null, [p]);
        const kw = t.tag === 'Succ' ? 'succ' : t.tag === 'Pred' ? 'pred' : 'iszero';
        const lax = t.tag === 'Pred' && bugs.has('pred-any');
        if (!lax && !eq(p.type, Nat)) return fail(rule, `the argument of ${kw} has type ${show(p.type)}, but must be Nat`, [p]);
        return node(rule, t.tag === 'IsZero' ? Bool : Nat, [p]);
      }

      case 'If': {
        const ps = [go(t.cond, ctx), go(t.then, ctx), go(t.else, ctx)];
        const [c, a, b] = ps.map((p) => p.type);
        if (c && !eq(c, Bool)) return fail('T-If', `the condition has type ${show(c)}, but must be Bool`, ps);
        if (a && b && !eq(a, b) && !bugs.has('if-then-type')) return fail('T-If', `the two branches must have the same type, but one is ${show(a)} and the other ${show(b)}`, ps);
        return node('T-If', c && a && b ? a : null, ps);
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
        const x = kindCheck(t.ann);
        if (x) return fail('T-Abs', x);
        const p = go(t.body, [...ctx, [t.param, t.ann]]);
        return node('T-Abs', p.type && arrow(t.ann, p.type), [p]);
      }

      case 'App': {
        const ps = [go(t.fn, ctx), go(t.arg, ctx)];
        const [f0, a] = ps.map((p) => p.type);
        if (!f0) return node('T-App', null, ps);
        const f = hd(f0);
        if (f.tag === 'Forall') return fail('T-App', `this has the polymorphic type ${show(f)}: apply it to a type first, t [T], then to a value`, ps);
        if (f.tag !== 'Arrow') return fail('T-App', `this applies something of type ${show(f)}, which is not a function${iso(f)}`, ps);
        if (!a) return node('T-App', null, ps);
        if (!eq(a, f.from) && !bugs.has('app-unchecked')) return fail('T-App', `the function expects an argument of type ${show(f.from)}, but the argument has type ${show(a)}`, ps);
        return node('T-App', f.to, ps);
      }

      case 'Pair': {
        const ps = [go(t.fst, ctx), go(t.snd, ctx)];
        const [a, b] = ps.map((p) => p.type);
        return node('T-Pair', a && b && prod(a, b), ps);
      }

      case 'Fst': case 'Snd': {
        const rule = t.tag === 'Fst' ? 'T-Proj1' : 'T-Proj2';
        const p = go(t.arg, ctx);
        if (!p.type) return node(rule, null, [p]);
        const P = hd(p.type);
        if (P.tag !== 'Prod') return fail(rule, `${t.tag.toLowerCase()} needs a pair, but its argument has type ${show(p.type)}${iso(P)}`, [p]);
        return node(rule, t.tag === 'Fst' ? P.left : P.right, [p]);
      }

      case 'Inl': case 'Inr': {
        const rule = t.tag === 'Inl' ? 'T-Inl' : 'T-Inr', kw = t.tag.toLowerCase();
        const p = go(t.arg, ctx);
        if (!t.ann) return fail(rule, `${kw} needs its type: write ${kw} t as T + U`, [p]);
        const ux = kindCheck(t.ann);
        if (ux) return fail(rule, ux, [p]);
        const S = hd(t.ann);
        if (S.tag !== 'Sum') return fail(rule, `${kw} … as T needs a sum type T₁ + T₂, but ${show(t.ann)} is not one${iso(S, `write fold (${kw} … as ${S.tag === 'Mu' ? show(unfoldMu(S)) : ''}) as ${show(S)}`)}`, [p]);
        if (!p.type) return node(rule, null, [p]);
        const side = t.tag === 'Inl' ? S.left : S.right;
        if (!eq(p.type, side)) return fail(rule, `${kw} of a ${show(p.type)}, but the ${t.tag === 'Inl' ? 'left' : 'right'} side of ${show(t.ann)} is ${show(side)}`, [p]);
        return node(rule, t.ann, [p]);
      }

      case 'Case': {
        const p0 = go(t.scrut, ctx);
        if (!p0.type) return node('T-Case', null, [p0]);
        const S = hd(p0.type);
        if (S.tag !== 'Sum') return fail('T-Case', `case needs a value of a sum type, but this one has type ${show(p0.type)}${iso(S, 'unfold it first, case unfold t of …')}`, [p0]);
        const { left: T1, right: T2 } = S;
        const ps = [p0, go(t.left, [...ctx, [t.lx, T1]]), go(t.right, [...ctx, [t.rx, bugs.has('case-swap-binding') ? T1 : T2]])];
        const a = ps[1].type, b = ps[2].type;
        if (a && b && !eq(a, b)) return fail('T-Case', `the two branches must have the same type, but one is ${show(a)} and the other ${show(b)}`, ps);
        return node('T-Case', a && b ? a : null, ps);
      }

      case 'Record': {
        const ps = t.fields.map((f) => go(f.term, ctx));
        if (ps.some((p) => !p.type)) return node('T-Rcd', null, ps);
        return node('T-Rcd', { tag: 'Record', fields: t.fields.map((f, i) => ({ label: f.label, type: ps[i].type! })) }, ps);
      }

      case 'Proj': {
        const p = go(t.arg, ctx);
        if (!p.type) return node('T-Proj', null, [p]);
        const R = hd(p.type);
        if (R.tag !== 'Record') return fail('T-Proj', `.${t.label} needs a record, but this has type ${show(p.type)}${iso(R, `unfold it first, (unfold t).${t.label}`)}`, [p]);
        const f = R.fields.find((f) => f.label === t.label);
        if (!f) return fail('T-Proj', `the record type ${show(p.type)} has no field ${t.label}`, [p]);
        return node('T-Proj', f.type, [p]);
      }

      case 'Let': {
        const p1 = go(t.value, ctx);
        if (!p1.type) return node('T-Let', null, [p1]);
        const p2 = go(t.body, [...ctx, [t.name, p1.type]]);
        return node('T-Let', p2.type, [p1, p2]);
      }

      case 'Absurd': {
        const p = go(t.arg, ctx);
        if (!p.type) return node('T-Absurd', null, [p]);
        if (p.type.tag !== 'Empty') return fail('T-Absurd', `absurd needs a term of type Empty (⊥), but this one has type ${show(p.type)}`, [p]);
        return node('T-Absurd', t.ann, [p]);
      }

      case 'CallCC': {
        const p = go(t.arg, ctx);
        if (!p.type) return node('T-CallCC', null, [p]);
        const T = p.type;
        if (T.tag !== 'Arrow' || T.from.tag !== 'Arrow' || !typeEq(T.from.from, T.to))
          return fail('T-CallCC', `callcc needs a function of type (A → B) → A, which receives the continuation, but its argument has type ${show(T)}`, [p]);
        return node('T-CallCC', T.to, [p]);
      }

      case 'Abort': {
        // only made by E-CallCC: its argument is the whole program, with a value in the hole
        const p = go(t.arg, ctx);
        return node('T-Abort', p.type ? t.ann : null, [p]);
      }

      case 'TAbs': {
        // If X is already a type variable in scope, rename it first: X in the context means the outer X.
        let { param, body } = t;
        if (typeVarsOf(ctx).has(param)) {
          const used = new Set([...typeVarsOf(ctx), ...JSON.stringify(body).match(/[A-Z][A-Za-z0-9_']*[₀-₉]*/g) ?? []]);
          const Y = freshTypeName(param, used);
          body = substTyInTerm(body, param, tvar(Y));
          param = Y;
        }
        const p = go(body, [...ctx, [param, kindEntry(t.kind)]]);
        const all: Type | null = p.type && (t.kind && t.kind.tag !== 'Star' ? { tag: 'Forall', name: param, kind: t.kind, body: p.type } : { tag: 'Forall', name: param, body: p.type });
        return node('T-TAbs', all, [p], param !== t.param ? { side: `${t.param} renamed to ${param}` } : {});
      }

      case 'TApp': {
        const p = go(t.fn, ctx);
        if (!p.type) return node('T-TApp', null, [p]);
        const A = hd(p.type);
        if (A.tag !== 'Forall') {
          kindCheck(t.arg, STAR);
          return fail('T-TApp', `this applies to a type something of type ${show(p.type)}, which is not polymorphic (a ∀ type)`, [p]);
        }
        const x = kindCheck(t.arg, A.kind ?? STAR, `${show(p.type)} is for every ${A.name} :: ${printKind(A.kind ?? STAR)}: it`);
        if (x) return fail('T-TApp', x, [p]);
        return node('T-TApp', beta(substTy(A.body, A.name, t.arg)), [p]);
      }

      case 'Pack': {
        // {*T, t} as ∃X. U  has type ∃X. U  when  t : [X := T] U
        const p = go(t.arg, ctx);
        const ex = kindCheck(t.ann);
        if (ex) return fail('T-Pack', ex, [p]);
        const E = hd(t.ann);
        if (E.tag !== 'Exists') return fail('T-Pack', `a package needs an existential type, {*T, t} as ∃X. U, but ${show(t.ann)} is not one`, [p]);
        const wx = kindCheck(t.witness, E.kind ?? STAR, `the witness for ${E.name} :: ${printKind(E.kind ?? STAR)}`);
        if (wx) return fail('T-Pack', wx, [p]);
        const want = beta(substTy(E.body, E.name, t.witness));
        if (!p.type) return node('T-Pack', null, [p]);
        if (!eq(p.type, want)) return fail('T-Pack', `with ${E.name} = ${show(t.witness)}, the implementation must have type ${show(want)}, but it has type ${show(p.type)}`, [p]);
        return node('T-Pack', t.ann, [p], { side: `${E.name} = ${show(t.witness)}` });
      }

      case 'Unpack': {
        // let {X, x} = t in u: X is a new type variable, x : U, and X must not escape in the type of u
        const p1 = go(t.value, ctx);
        if (!p1.type) return node('T-Unpack', null, [p1]);
        const E = hd(p1.type);
        if (E.tag !== 'Exists') return fail('T-Unpack', `let {${t.tyName}, ${t.name}} = … opens a package, of an existential type ∃X. U, but this has type ${show(p1.type)}`, [p1]);
        let { tyName, body } = t;
        const inScope = typeVarsOf(ctx);
        if (inScope.has(tyName)) {
          const used = new Set([...inScope, ...JSON.stringify(body).match(/[A-Z][A-Za-z0-9_']*[₀-₉]*/g) ?? []]);
          const Y = freshTypeName(tyName, used);
          body = substTyInTerm(body, tyName, tvar(Y));
          tyName = Y;
        }
        const U = substTy(E.body, E.name, tvar(tyName));
        const p2 = go(body, [...ctx, [tyName, kindEntry(E.kind)], [t.name, U]]);
        const ps = [p1, p2];
        if (!p2.type) return node('T-Unpack', null, ps);
        if ((defs ? ftvNormal(p2.type, defs) : ftvType(p2.type)).has(tyName)) {
          return fail('T-Unpack', `the result has type ${show(p2.type)}, which mentions the abstract type ${tyName}: ${tyName} only exists inside this let, so it can't escape`, ps);
        }
        return node('T-Unpack', p2.type, ps, tyName !== t.tyName ? { side: `${t.tyName} renamed to ${tyName}` } : { side: `${tyName} ∉ ${show(p2.type)}` });
      }

      case 'Fix': {
        const p = go(t.arg, ctx);
        if (!p.type) return node('T-Fix', null, [p]);
        const F = hd(p.type);
        if (F.tag !== 'Arrow') return fail('T-Fix', `fix needs a function, but its argument has type ${show(p.type)}`, [p]);
        if (!eq(F.from, F.to) && !bugs.has('fix-any')) return fail('T-Fix', `fix needs a function from a type to itself, T → T, but its argument has type ${show(p.type)}`, [p]);
        // (equi-recursive: the two sides are equal but may be written differently; keep the annotation's)
        return node('T-Fix', rec === 'equi' ? F.from : F.to, [p]);
      }

      // chapter 14: fold t as μX. T has type μX. T when t has the unfolding; unfold goes back
      case 'Fold': {
        const p = go(t.arg, ctx);
        const x = kindCheck(t.ann);
        if (x) return fail('T-Fold', x, [p]);
        const M = t.ann;
        if (M.tag !== 'Mu') return fail('T-Fold', `fold … as T needs a recursive type μX. U, but ${show(M)} is not one`, [p]);
        const want = unfoldMu(M);
        if (!p.type) return node('T-Fold', null, [p]);
        if (!eq(p.type, want)) return fail('T-Fold', `fold … as ${show(M)} needs a term of its unfolding, ${show(want)}, but this one has type ${show(p.type)}`, [p]);
        return node('T-Fold', M, [p]);
      }
      case 'Unfold': {
        const p = go(t.arg, ctx);
        if (!p.type) return node('T-Unfold', null, [p]);
        const M = p.type;
        if (M.tag !== 'Mu') return fail('T-Unfold', `unfold needs a term of a recursive type μX. U, but this one has type ${show(M)}`, [p]);
        return node('T-Unfold', unfoldMu(M), [p]);
      }
      // chapter 15: a cast ⟨B ⇐ A⟩ t, inserted by elaboration, has type B when t has type A and A ~ B
      case 'Cast': {
        const p = go(t.arg, ctx);
        if (!p.type) return node('T-Cast', null, [p]);
        if (!eq(p.type, t.from)) return fail('T-Cast', `the cast expects a ${show(t.from)}, but this has type ${show(p.type)}`, [p]);
        if (!consistent(t.from, t.to)) return fail('T-Cast', `${show(t.from)} and ${show(t.to)} are not consistent: this cast would always fail`, [p]);
        return node('T-Cast', t.to, [p], { side: `${show(t.from)} ~ ${show(t.to)}` });
      }
      case 'Blame': return node('T-Blame', t.ann);
      default:
        return fail('—', 'this construct is not part of this language');
    }
  };
  return go(t, ctx);
}

/** The first error in a derivation, in reading order (premises first). */
export function firstError(d: Derivation): Derivation | null {
  for (const p of d.premises) {
    const e = firstError(p);
    if (e) return e;
  }
  return d.error ? d : null;
}

export function allErrors(d: Derivation, out: Derivation[] = []): Derivation[] {
  for (const p of d.premises) allErrors(p, out);
  if (d.error) out.push(d);
  return out;
}

export function typeOf(t: Term, ctx: Ctx = [], globals: Globals = new Map(), bugs: Bugs = NO_BUGS, opts: CheckOptions = {}): Type | null {
  return derive(t, ctx, globals, bugs, opts).type;
}

export interface ItemResult {
  /** The definition's name, or null for the program's final expression. */
  name: string | null;
  line: number;
  derivation: Derivation;
  type: Type | null;
}

/** Type-check every item of a program, in order. */
export function checkProgram(prog: Program, bugs: Bugs = NO_BUGS, opts: CheckOptions = {}): ItemResult[] {
  const globals = new Map<string, Type | null>();
  const out: ItemResult[] = [];
  for (const d of prog.defs) {
    const derivation = derive(d.term, [], globals, bugs, opts);
    globals.set(d.name, derivation.type);
    out.push({ name: d.name, line: d.line, derivation, type: derivation.type });
  }
  if (prog.main) {
    const derivation = derive(prog.main.term, [], globals, bugs, opts);
    out.push({ name: null, line: prog.main.line, derivation, type: derivation.type });
  }
  return out;
}

export function depth(d: Derivation): number {
  return 1 + Math.max(0, ...d.premises.map(depth));
}
