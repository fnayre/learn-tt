// Type checking as building a derivation tree.
//
// The checker doesn't just answer "well typed or not": it builds the derivation
// of Γ ⊢ t : T, one node per rule application. When a rule doesn't apply, the
// node that fails carries the error and its ancestors have no type.

import type { Program } from './parser';
import { printType } from './print';
import { type Term, type Type, Bool, Nat, arrow, typeEq } from './syntax';

export type Ctx = readonly (readonly [string, Type])[];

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
}

/** Types of the top-level definitions; null for a definition that failed to type-check. */
export type Globals = ReadonlyMap<string, Type | null>;

const show = printType;

export function derive(t: Term, ctx: Ctx = [], globals: Globals = new Map()): Derivation {
  const node = (rule: string, type: Type | null, premises: Derivation[] = [], extra: Partial<Derivation> = {}): Derivation =>
    ({ rule, ctx, term: t, type, premises, ...extra });
  const fail = (rule: string, error: string, premises: Derivation[] = []) => node(rule, null, premises, { error });

  switch (t.tag) {
    case 'True': return node('T-True', Bool);
    case 'False': return node('T-False', Bool);
    case 'Zero': return node('T-Zero', Nat);

    case 'Succ': case 'Pred': case 'IsZero': {
      const rule = t.tag === 'Succ' ? 'T-Succ' : t.tag === 'Pred' ? 'T-Pred' : 'T-IsZero';
      const p = derive(t.arg, ctx, globals);
      if (!p.type) return node(rule, null, [p]);
      const kw = t.tag === 'Succ' ? 'succ' : t.tag === 'Pred' ? 'pred' : 'iszero';
      if (!typeEq(p.type, Nat)) return fail(rule, `the argument of ${kw} has type ${show(p.type)}, but must be Nat`, [p]);
      return node(rule, t.tag === 'IsZero' ? Bool : Nat, [p]);
    }

    case 'If': {
      const ps = [derive(t.cond, ctx, globals), derive(t.then, ctx, globals), derive(t.else, ctx, globals)];
      const [c, a, b] = ps.map((p) => p.type);
      if (c && !typeEq(c, Bool)) return fail('T-If', `the condition has type ${show(c)}, but must be Bool`, ps);
      if (a && b && !typeEq(a, b)) return fail('T-If', `the two branches must have the same type, but one is ${show(a)} and the other ${show(b)}`, ps);
      return node('T-If', c && a && b ? a : null, ps);
    }

    case 'Var': {
      for (let i = ctx.length - 1; i >= 0; i--) {
        if (ctx[i][0] === t.name) return node('T-Var', ctx[i][1], [], { side: `${t.name}:${show(ctx[i][1])} ∈ Γ` });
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
      const p = derive(t.body, [...ctx, [t.param, t.ann]], globals);
      return node('T-Abs', p.type && arrow(t.ann, p.type), [p]);
    }

    case 'App': {
      const ps = [derive(t.fn, ctx, globals), derive(t.arg, ctx, globals)];
      const [f, a] = ps.map((p) => p.type);
      if (!f) return node('T-App', null, ps);
      if (f.tag !== 'Arrow') return fail('T-App', `this applies something of type ${show(f)}, which is not a function`, ps);
      if (!a) return node('T-App', null, ps);
      if (!typeEq(f.from, a)) return fail('T-App', `the function expects an argument of type ${show(f.from)}, but the argument has type ${show(a)}`, ps);
      return node('T-App', f.to, ps);
    }
  }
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

export function typeOf(t: Term, ctx: Ctx = [], globals: Globals = new Map()): Type | null {
  return derive(t, ctx, globals).type;
}

export interface ItemResult {
  /** The definition's name, or null for the program's final expression. */
  name: string | null;
  line: number;
  derivation: Derivation;
  type: Type | null;
}

/** Type-check every item of a program, in order. */
export function checkProgram(prog: Program): ItemResult[] {
  const globals = new Map<string, Type | null>();
  const out: ItemResult[] = [];
  for (const d of prog.defs) {
    const derivation = derive(d.term, [], globals);
    globals.set(d.name, derivation.type);
    out.push({ name: d.name, line: d.line, derivation, type: derivation.type });
  }
  if (prog.main) {
    const derivation = derive(prog.main.term, [], globals);
    out.push({ name: null, line: prog.main.line, derivation, type: derivation.type });
  }
  return out;
}

export function depth(d: Derivation): number {
  return 1 + Math.max(0, ...d.premises.map(depth));
}
