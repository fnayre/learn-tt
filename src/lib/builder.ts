// Building a typing derivation goal-first, one rule at a time (the rule game of chapter 3).
//
// A goal is a judgment Γ ⊢ t : T to prove. Applying a rule checks that the rule's
// conclusion matches the goal, and returns the rule's premises as new goals.
// T-App is the one rule whose premises mention a type that isn't in its conclusion:
// the type of the argument. The player has to supply it.

import { printType } from './print';
import { type Term, type Type, Bool, Nat, arrow, typeEq } from './syntax';
import { type Ctx, typeOf } from './typecheck';

export interface Goal { ctx: Ctx; term: Term; type: Type }

export const GAME_RULES = ['T-True', 'T-False', 'T-Zero', 'T-Succ', 'T-Pred', 'T-IsZero', 'T-If', 'T-Var', 'T-Abs', 'T-App'] as const;
export type GameRule = (typeof GAME_RULES)[number];

export type RuleResult =
  | { ok: true; premises: Goal[]; side?: string }
  | { ok: false; reason: string; needsArgType?: boolean };

const RULE_SHAPE: Record<GameRule, { tag: Term['tag']; shape: string }> = {
  'T-True': { tag: 'True', shape: 'true' },
  'T-False': { tag: 'False', shape: 'false' },
  'T-Zero': { tag: 'Zero', shape: '0' },
  'T-Succ': { tag: 'Succ', shape: 'succ t' },
  'T-Pred': { tag: 'Pred', shape: 'pred t' },
  'T-IsZero': { tag: 'IsZero', shape: 'iszero t' },
  'T-If': { tag: 'If', shape: 'if t₁ then t₂ else t₃' },
  'T-Var': { tag: 'Var', shape: 'a variable x' },
  'T-Abs': { tag: 'Lam', shape: 'a λ-abstraction λx:T₁. t' },
  'T-App': { tag: 'App', shape: 'an application t₁ t₂' },
};

export function describeTerm(t: Term): string {
  switch (t.tag) {
    case 'Var': return 'a variable';
    case 'Lam': return 'a λ-abstraction';
    case 'App': return 'an application';
    case 'If': return 'an if';
    case 'True': return 'true';
    case 'False': return 'false';
    case 'Zero': return '0';
    case 'Succ': return 'a succ';
    case 'Pred': return 'a pred';
    case 'IsZero': return 'an iszero';
    default: return `a ${t.tag.toLowerCase()}`;
  }
}

export function applyRule(goal: Goal, rule: GameRule, argType?: Type): RuleResult {
  const { ctx, term: t, type: T } = goal;
  const { tag, shape } = RULE_SHAPE[rule];
  if (t.tag !== tag) return { ok: false, reason: `${rule} only proves judgments about ${shape}, and this term is ${describeTerm(t)}.` };
  const mustBe = (U: Type): RuleResult | null =>
    typeEq(T, U) ? null : { ok: false, reason: `${rule} concludes that the term has type ${printType(U)}, but the goal asks for ${printType(T)}.` };

  switch (t.tag) {
    case 'True': case 'False': return mustBe(Bool) ?? { ok: true, premises: [] };
    case 'Zero': return mustBe(Nat) ?? { ok: true, premises: [] };
    case 'Succ': case 'Pred': return mustBe(Nat) ?? { ok: true, premises: [{ ctx, term: t.arg, type: Nat }] };
    case 'IsZero': return mustBe(Bool) ?? { ok: true, premises: [{ ctx, term: t.arg, type: Nat }] };
    case 'If': return { ok: true, premises: [{ ctx, term: t.cond, type: Bool }, { ctx, term: t.then, type: T }, { ctx, term: t.else, type: T }] };
    case 'Var': {
      for (let i = ctx.length - 1; i >= 0; i--) {
        if (ctx[i][0] !== t.name) continue;
        const U = ctx[i][1];
        if (!typeEq(U, T)) return { ok: false, reason: `The context says ${t.name}:${printType(U)}, so T-Var can only prove ${t.name} : ${printType(U)}, not ${printType(T)}.` };
        return { ok: true, premises: [], side: `${t.name}:${printType(U)} ∈ Γ` };
      }
      return { ok: false, reason: `${t.name} is not in the context Γ, so T-Var can't give it a type.` };
    }
    case 'Lam': {
      if (!t.ann) return { ok: false, reason: `The parameter ${t.param} has no type annotation.` };
      if (T.tag !== 'Arrow') return { ok: false, reason: `T-Abs concludes that a λ has a function type T₁ → T₂, but the goal asks for ${printType(T)}.` };
      if (!typeEq(T.from, t.ann)) return { ok: false, reason: `The λ says its parameter has type ${printType(t.ann)}, but the goal's type ${printType(T)} expects a function from ${printType(T.from)}.` };
      return { ok: true, premises: [{ ctx: [...ctx, [t.param, t.ann]], term: t.body, type: T.to }] };
    }
    case 'App': {
      if (!argType) return { ok: false, needsArgType: true, reason: 'T-App needs the type T₁ of the argument: it appears in the premises but not in the conclusion.' };
      return { ok: true, premises: [{ ctx, term: t.fn, type: arrow(argType, T) }, { ctx, term: t.arg, type: argType }] };
    }
    default: return { ok: false, reason: `The rule game doesn't cover ${describeTerm(t)}.` };
  }
}

/** The rule a type checker would pick for this goal, and for T-App the argument type it would compute. */
export function hint(goal: Goal): { rule: GameRule; argType?: Type } {
  const rule = GAME_RULES.find((r) => RULE_SHAPE[r].tag === goal.term.tag)!;
  if (goal.term.tag !== 'App') return { rule };
  return { rule, argType: typeOf(goal.term.arg, goal.ctx) ?? undefined };
}

/** A goal tree, as the player builds it. */
export interface GameNode {
  goal: Goal;
  rule: GameRule | null;
  side?: string;
  children: GameNode[];
}

export const openNode = (goal: Goal): GameNode => ({ goal, rule: null, children: [] });

export function isComplete(n: GameNode): boolean {
  return n.rule !== null && n.children.every(isComplete);
}

export function countOpen(n: GameNode): number {
  return n.rule === null ? 1 : n.children.reduce((k, c) => k + countOpen(c), 0);
}
