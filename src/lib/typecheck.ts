// Type checking as building a derivation tree.
//
// The checker doesn't just answer "well typed or not": it builds the derivation
// of Γ ⊢ t : T, one node per rule application. When a rule doesn't apply, the
// node that fails carries the error and its ancestors have no type.

import type { Program } from './parser';
import { printType } from './print';
import { type Bugs, NO_BUGS } from './bugs';
import { type Term, type Type, Bool, Nat, Unit, arrow, freshTypeName, ftvType, prod, substTy, substTyInTerm, tvar, typeEq } from './syntax';

export type Ctx = readonly (readonly [string, Type])[];

/**
 * In a context, a type variable X bound by ΛX (chapter 9) is the entry [X, KIND]: read it
 * as "X is a type". Compared by identity, so it can't be confused with a term's type.
 */
export const KIND: Type = { tag: 'Var', name: '*' };
const typeVarsOf = (ctx: Ctx) => new Set(ctx.filter(([, T]) => T === KIND).map(([x]) => x));

export interface CheckOptions {
  /** System F: every type variable in a type must be bound, by ∀ or by an enclosing Λ. */
  closedTypes?: boolean;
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
  /** How to show the context, when it holds more than types (chapter 8: type schemes). */
  ctxText?: string;
}

/** Types of the top-level definitions; null for a definition that failed to type-check. */
export type Globals = ReadonlyMap<string, Type | null>;

const show = printType;

/** The type of the primitive `eq` (chapter 10): ∀X. X → X → Bool. */
export const EQ_TYPE: Type = { tag: 'Forall', name: 'X', body: arrow(tvar('X'), arrow(tvar('X'), Bool)) };

/** Build the derivation of Γ ⊢ t : T. `bugs` enables deliberately wrong rules (see bugs.ts). */
export function derive(t: Term, ctx: Ctx = [], globals: Globals = new Map(), bugs: Bugs = NO_BUGS, opts: CheckOptions = {}): Derivation {
  const go = (t: Term, ctx: Ctx): Derivation => {
    const node = (rule: string, type: Type | null, premises: Derivation[] = [], extra: Partial<Derivation> = {}): Derivation =>
      ({ rule, ctx, term: t, type, premises, ...extra });
    const fail = (rule: string, error: string, premises: Derivation[] = []) => node(rule, null, premises, { error });
    /** An annotation's type variables must be in scope (System F). */
    const unbound = (T: Type): string | null => {
      if (!opts.closedTypes) return null;
      const scope = typeVarsOf(ctx);
      for (const x of ftvType(T)) if (!scope.has(x)) return x;
      return null;
    };
    const notInScope = (x: string) => `the type variable ${x} is not in scope: bind it with ΛX. … or ∀X. …`;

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
        if (!lax && !typeEq(p.type, Nat)) return fail(rule, `the argument of ${kw} has type ${show(p.type)}, but must be Nat`, [p]);
        return node(rule, t.tag === 'IsZero' ? Bool : Nat, [p]);
      }

      case 'If': {
        const ps = [go(t.cond, ctx), go(t.then, ctx), go(t.else, ctx)];
        const [c, a, b] = ps.map((p) => p.type);
        if (c && !typeEq(c, Bool)) return fail('T-If', `the condition has type ${show(c)}, but must be Bool`, ps);
        if (a && b && !typeEq(a, b) && !bugs.has('if-then-type')) return fail('T-If', `the two branches must have the same type, but one is ${show(a)} and the other ${show(b)}`, ps);
        return node('T-If', c && a && b ? a : null, ps);
      }

      case 'Var': {
        for (let i = ctx.length - 1; i >= 0; i--) {
          if (ctx[i][0] === t.name && ctx[i][1] !== KIND) return node('T-Var', ctx[i][1], [], { side: `${t.name}:${show(ctx[i][1])} ∈ Γ` });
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
        const x = unbound(t.ann);
        if (x) return fail('T-Abs', notInScope(x));
        const p = go(t.body, [...ctx, [t.param, t.ann]]);
        return node('T-Abs', p.type && arrow(t.ann, p.type), [p]);
      }

      case 'App': {
        const ps = [go(t.fn, ctx), go(t.arg, ctx)];
        const [f, a] = ps.map((p) => p.type);
        if (!f) return node('T-App', null, ps);
        if (f.tag === 'Forall') return fail('T-App', `this has the polymorphic type ${show(f)}: apply it to a type first, t [T], then to a value`, ps);
        if (f.tag !== 'Arrow') return fail('T-App', `this applies something of type ${show(f)}, which is not a function`, ps);
        if (!a) return node('T-App', null, ps);
        if (!typeEq(f.from, a) && !bugs.has('app-unchecked')) return fail('T-App', `the function expects an argument of type ${show(f.from)}, but the argument has type ${show(a)}`, ps);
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
        if (p.type.tag !== 'Prod') return fail(rule, `${t.tag.toLowerCase()} needs a pair, but its argument has type ${show(p.type)}`, [p]);
        return node(rule, t.tag === 'Fst' ? p.type.left : p.type.right, [p]);
      }

      case 'Inl': case 'Inr': {
        const rule = t.tag === 'Inl' ? 'T-Inl' : 'T-Inr', kw = t.tag.toLowerCase();
        const p = go(t.arg, ctx);
        if (!t.ann) return fail(rule, `${kw} needs its type: write ${kw} t as T + U`, [p]);
        const ux = unbound(t.ann);
        if (ux) return fail(rule, notInScope(ux), [p]);
        if (t.ann.tag !== 'Sum') return fail(rule, `${kw} … as T needs a sum type T₁ + T₂, but ${show(t.ann)} is not one`, [p]);
        if (!p.type) return node(rule, null, [p]);
        const side = t.tag === 'Inl' ? t.ann.left : t.ann.right;
        if (!typeEq(p.type, side)) return fail(rule, `${kw} of a ${show(p.type)}, but the ${t.tag === 'Inl' ? 'left' : 'right'} side of ${show(t.ann)} is ${show(side)}`, [p]);
        return node(rule, t.ann, [p]);
      }

      case 'Case': {
        const p0 = go(t.scrut, ctx);
        if (!p0.type) return node('T-Case', null, [p0]);
        if (p0.type.tag !== 'Sum') return fail('T-Case', `case needs a value of a sum type, but this one has type ${show(p0.type)}`, [p0]);
        const { left: T1, right: T2 } = p0.type;
        const ps = [p0, go(t.left, [...ctx, [t.lx, T1]]), go(t.right, [...ctx, [t.rx, bugs.has('case-swap-binding') ? T1 : T2]])];
        const a = ps[1].type, b = ps[2].type;
        if (a && b && !typeEq(a, b)) return fail('T-Case', `the two branches must have the same type, but one is ${show(a)} and the other ${show(b)}`, ps);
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
        if (p.type.tag !== 'Record') return fail('T-Proj', `.${t.label} needs a record, but this has type ${show(p.type)}`, [p]);
        const f = p.type.fields.find((f) => f.label === t.label);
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
        const p = go(body, [...ctx, [param, KIND]]);
        return node('T-TAbs', p.type && { tag: 'Forall', name: param, body: p.type }, [p], param !== t.param ? { side: `${t.param} renamed to ${param}` } : {});
      }

      case 'TApp': {
        const p = go(t.fn, ctx);
        if (!p.type) return node('T-TApp', null, [p]);
        const x = unbound(t.arg);
        if (x) return fail('T-TApp', notInScope(x), [p]);
        if (p.type.tag !== 'Forall') return fail('T-TApp', `this applies to a type something of type ${show(p.type)}, which is not polymorphic (a ∀ type)`, [p]);
        return node('T-TApp', substTy(p.type.body, p.type.name, t.arg), [p]);
      }

      case 'Pack': {
        // {*T, t} as ∃X. U  has type ∃X. U  when  t : [X := T] U
        const p = go(t.arg, ctx);
        const x = unbound(t.witness) ?? unbound(t.ann);
        if (x) return fail('T-Pack', notInScope(x), [p]);
        if (t.ann.tag !== 'Exists') return fail('T-Pack', `a package needs an existential type, {*T, t} as ∃X. U, but ${show(t.ann)} is not one`, [p]);
        const want = substTy(t.ann.body, t.ann.name, t.witness);
        if (!p.type) return node('T-Pack', null, [p]);
        if (!typeEq(p.type, want)) return fail('T-Pack', `with ${t.ann.name} = ${show(t.witness)}, the implementation must have type ${show(want)}, but it has type ${show(p.type)}`, [p]);
        return node('T-Pack', t.ann, [p], { side: `${t.ann.name} = ${show(t.witness)}` });
      }

      case 'Unpack': {
        // let {X, x} = t in u: X is a new type variable, x : U, and X must not escape in the type of u
        const p1 = go(t.value, ctx);
        if (!p1.type) return node('T-Unpack', null, [p1]);
        if (p1.type.tag !== 'Exists') return fail('T-Unpack', `let {${t.tyName}, ${t.name}} = … opens a package, of an existential type ∃X. U, but this has type ${show(p1.type)}`, [p1]);
        let { tyName, body } = t;
        const inScope = typeVarsOf(ctx);
        if (inScope.has(tyName)) {
          const used = new Set([...inScope, ...JSON.stringify(body).match(/[A-Z][A-Za-z0-9_']*[₀-₉]*/g) ?? []]);
          const Y = freshTypeName(tyName, used);
          body = substTyInTerm(body, tyName, tvar(Y));
          tyName = Y;
        }
        const U = substTy(p1.type.body, p1.type.name, tvar(tyName));
        const p2 = go(body, [...ctx, [tyName, KIND], [t.name, U]]);
        const ps = [p1, p2];
        if (!p2.type) return node('T-Unpack', null, ps);
        if (ftvType(p2.type).has(tyName)) {
          return fail('T-Unpack', `the result has type ${show(p2.type)}, which mentions the abstract type ${tyName}: ${tyName} only exists inside this let, so it can't escape`, ps);
        }
        return node('T-Unpack', p2.type, ps, tyName !== t.tyName ? { side: `${t.tyName} renamed to ${tyName}` } : { side: `${tyName} ∉ ${show(p2.type)}` });
      }

      case 'Fix': {
        const p = go(t.arg, ctx);
        if (!p.type) return node('T-Fix', null, [p]);
        if (p.type.tag !== 'Arrow') return fail('T-Fix', `fix needs a function, but its argument has type ${show(p.type)}`, [p]);
        if (!typeEq(p.type.from, p.type.to) && !bugs.has('fix-any')) return fail('T-Fix', `fix needs a function from a type to itself, T → T, but its argument has type ${show(p.type)}`, [p]);
        return node('T-Fix', p.type.to, [p]);
      }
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
