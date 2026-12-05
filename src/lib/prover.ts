// A tiny proof assistant for propositional logic (chapter 6).
//
// A proof is built goal-first, like the rule game of chapter 3, but now the term is
// not given: each rule (each *tactic*) builds part of it, and leaves *holes* for the
// premises still to prove. When no hole is left, the term is a program whose type is
// the proposition: a proof.
//
// Two decision procedures say in advance whether a proposition can be proved:
// truth tables for classical logic, and Dyckhoff's contraction-free sequent calculus
// G4ip for intuitionistic logic. The automatic prover uses the second to know which
// tactics lead somewhere.

import { printProp, printType } from './print';
import { type Term, type Type, Empty, app, arrow, typeEq, v } from './syntax';
import type { Ctx } from './typecheck';

// ---------- deciding provability ----------

const key = (T: Type): string => printType(T);

function vars(T: Type, out = new Set<string>()): Set<string> {
  if (T.tag === 'Var') out.add(T.name);
  if (T.tag === 'Arrow') { vars(T.from, out); vars(T.to, out); }
  if (T.tag === 'Prod' || T.tag === 'Sum') { vars(T.left, out); vars(T.right, out); }
  return out;
}

/** The truth value of T, with ⊤ true, ⊥ false, × and, + or, → implies. */
function truth(T: Type, val: ReadonlyMap<string, boolean>): boolean {
  switch (T.tag) {
    case 'Var': return val.get(T.name) ?? false;
    case 'Unit': return true;
    case 'Empty': return false;
    case 'Prod': return truth(T.left, val) && truth(T.right, val);
    case 'Sum': return truth(T.left, val) || truth(T.right, val);
    case 'Arrow': return !truth(T.from, val) || truth(T.to, val);
    default: return true; // Bool, Nat…: inhabited types count as true
  }
}

/** A valuation that makes T false, or null if T is a classical tautology. */
export function countermodel(T: Type): Map<string, boolean> | null {
  const names = [...vars(T)];
  for (let m = 0; m < 1 << names.length; m++) {
    const val = new Map(names.map((x, i) => [x, !!(m & (1 << i))]));
    if (!truth(T, val)) return val;
  }
  return null;
}

export const classicallyValid = (T: Type) => countermodel(T) === null;

/**
 * Is Γ ⇒ G provable in intuitionistic propositional logic? Dyckhoff's G4ip (1992):
 * a sequent calculus in which every rule makes the sequent smaller, so proof search
 * terminates without loop checking.
 */
export function provable(gamma: readonly Type[], goal: Type): boolean {
  const k = gamma.map(key).sort().join(';') + '⇒' + key(goal);
  let r = provableCache.get(k);
  if (r === undefined) {
    r = g4(gamma.slice(), goal, new Map());
    if (provableCache.size > 20000) provableCache.clear();
    provableCache.set(k, r);
  }
  return r;
}
const provableCache = new Map<string, boolean>();

function g4(G: Type[], goal: Type, memo: Map<string, boolean>): boolean {
  const k = G.map(key).sort().join(';') + '⇒' + key(goal);
  const known = memo.get(k);
  if (known !== undefined) return known;
  memo.set(k, false); // a sequent that depends on itself is not provable through that path
  const r = g4step(G, goal, memo);
  memo.set(k, r);
  return r;
}

function g4step(G: Type[], goal: Type, memo: Map<string, boolean>): boolean {
  const without = (i: number, ...add: Type[]) => [...G.slice(0, i), ...G.slice(i + 1), ...add];
  const has = (T: Type) => G.some((U) => typeEq(U, T));
  // Invertible left rules: decompose hypotheses.
  for (let i = 0; i < G.length; i++) {
    const H = G[i];
    switch (H.tag) {
      case 'Empty': return true;
      case 'Unit': return g4(without(i), goal, memo);
      case 'Prod': return g4(without(i, H.left, H.right), goal, memo);
      case 'Sum': return g4(without(i, H.left), goal, memo) && g4(without(i, H.right), goal, memo);
      case 'Arrow': {
        const A = H.from, B = H.to;
        if (A.tag === 'Unit') return g4(without(i, B), goal, memo);
        if (A.tag === 'Empty') return g4(without(i), goal, memo);
        if (A.tag === 'Prod') return g4(without(i, arrow(A.left, arrow(A.right, B))), goal, memo);
        if (A.tag === 'Sum') return g4(without(i, arrow(A.left, B), arrow(A.right, B)), goal, memo);
        if (A.tag !== 'Arrow' && has(A)) return g4(without(i, B), goal, memo);
      }
    }
  }
  // Invertible right rules.
  if (goal.tag === 'Unit' || has(goal)) return true;
  if (goal.tag === 'Prod') return g4(G, goal.left, memo) && g4(G, goal.right, memo);
  if (goal.tag === 'Arrow') return g4([...G, goal.from], goal.to, memo);
  // Non-invertible rules: try each.
  if (goal.tag === 'Sum' && (g4(G, goal.left, memo) || g4(G, goal.right, memo))) return true;
  for (let i = 0; i < G.length; i++) {
    const H = G[i];
    if (H.tag === 'Arrow' && H.from.tag === 'Arrow') {
      const { from: C, to: D } = H.from, B = H.to;
      if (g4(without(i, arrow(D, B)), H.from, memo) && g4(without(i, B), goal, memo)) return true;
    }
  }
  return false;
}

// ---------- proofs with holes ----------

export type Tactic =
  | { kind: 'intro'; name: string }
  | { kind: 'split' }
  | { kind: 'left' }
  | { kind: 'right' }
  | { kind: 'trivial' }
  | { kind: 'exfalso' }
  | { kind: 'exact'; hyp: string }
  | { kind: 'apply'; hyp: string }
  | { kind: 'have'; hyp: string; name: string }
  | { kind: 'destruct'; hyp: string; names: [string, string] }
  | { kind: 'cases'; hyp: string; names: [string, string] }
  | { kind: 'absurd'; hyp: string }
  /** Classical logic only (chapter 7): reductio ad absurdum, written with callcc. */
  | { kind: 'raa'; name: string };

export interface ProofNode {
  ctx: Ctx;
  goal: Type;
  tactic: Tactic | null;
  children: ProofNode[];
}

export const newProof = (goal: Type, ctx: Ctx = []): ProofNode => ({ ctx, goal, tactic: null, children: [] });

const lookup = (ctx: Ctx, x: string): Type | null => {
  for (let i = ctx.length - 1; i >= 0; i--) if (ctx[i][0] === x) return ctx[i][1];
  return null;
};

/** The premises of an n-ary implication A₁ → … → Aₙ → R whose conclusion is `goal`, or null. */
function premisesFor(T: Type, goal: Type): Type[] | null {
  const args: Type[] = [];
  for (let U = T; ; U = U.to) {
    if (args.length > 0 && typeEq(U, goal)) return args;
    if (U.tag !== 'Arrow') return null;
    args.push(U.from);
  }
}

/** A readable fresh name for a hypothesis of type T: a for A, f for an implication, n for a negation… */
export function nameFor(T: Type, taken: ReadonlySet<string>): string {
  const base = T.tag === 'Var' ? T.name.toLowerCase().replace(/[^a-z0-9]/g, '') || 'x'
    : T.tag === 'Arrow' ? (T.to.tag === 'Empty' ? 'n' + (T.from.tag === 'Var' ? T.from.name.toLowerCase() : '') : 'f')
    : T.tag === 'Prod' ? 'p' : T.tag === 'Sum' ? 's' : T.tag === 'Empty' ? 'bot' : T.tag === 'Unit' ? 'u' : 'x';
  if (!taken.has(base)) return base;
  for (let i = 2; ; i++) if (!taken.has(base + i)) return base + i;
}

export function namesIn(n: ProofNode, out = new Set<string>()): Set<string> {
  for (const [x] of n.ctx) out.add(x);
  for (const c of n.children) namesIn(c, out);
  return out;
}

export interface TacticOption {
  tactic: Tactic;
  /** The natural deduction rule, e.g. →I. */
  rule: string;
  /** What it does, in words. */
  label: string;
}

/** Every tactic that applies to an open goal. `taken`: names already used in the proof. */
export function tacticsFor(n: ProofNode, taken: ReadonlySet<string>, classical = false): TacticOption[] {
  const out: TacticOption[] = [];
  const G = n.goal, P = printProp;
  const used = new Set(taken);
  const fresh = (T: Type) => { const x = nameFor(T, used); used.add(x); return x; };
  if (G.tag === 'Arrow') {
    const x = nameFor(G.from, taken);
    out.push({ tactic: { kind: 'intro', name: x }, rule: '→I', label: G.to.tag === 'Empty' ? `assume ${P(G.from)} (call it ${x}), and derive ⊥` : `assume ${P(G.from)} (call it ${x}), and prove ${P(G.to)}` });
  }
  if (G.tag === 'Prod') out.push({ tactic: { kind: 'split' }, rule: '∧I', label: `prove ${P(G.left)} and ${P(G.right)} separately` });
  if (G.tag === 'Sum') {
    out.push({ tactic: { kind: 'left' }, rule: '∨I₁', label: `prove the left side, ${P(G.left)}` });
    out.push({ tactic: { kind: 'right' }, rule: '∨I₂', label: `prove the right side, ${P(G.right)}` });
  }
  if (G.tag === 'Unit') out.push({ tactic: { kind: 'trivial' }, rule: '⊤I', label: '⊤ is always true' });
  for (const [h, T] of [...n.ctx].reverse()) {
    if (lookup(n.ctx, h) !== T) continue; // shadowed
    if (typeEq(T, G)) out.push({ tactic: { kind: 'exact', hyp: h }, rule: 'hyp', label: `${h} is exactly the goal` });
    if (T.tag === 'Empty') out.push({ tactic: { kind: 'absurd', hyp: h }, rule: '⊥E', label: `${h} is a proof of ⊥: anything follows` });
    const args = premisesFor(T, G);
    if (args) out.push({ tactic: { kind: 'apply', hyp: h }, rule: '→E', label: `the goal follows from ${h} once you prove ${args.map(P).join(' and ')}` });
    if (T.tag === 'Arrow' && !(args && args.length === 1)) {
      const name = fresh(T.to);
      out.push({ tactic: { kind: 'have', hyp: h, name }, rule: '→E', label: `prove ${P(T.from)}, then use ${h} to get ${P(T.to)} (as ${name})` });
    }
    if (T.tag === 'Prod') {
      const names: [string, string] = [fresh(T.left), fresh(T.right)];
      out.push({ tactic: { kind: 'destruct', hyp: h, names }, rule: '∧E', label: `split ${h} into ${names[0]}: ${P(T.left)} and ${names[1]}: ${P(T.right)}` });
    }
    if (T.tag === 'Sum') {
      const names: [string, string] = [fresh(T.left), fresh(T.right)];
      out.push({ tactic: { kind: 'cases', hyp: h, names }, rule: '∨E', label: `case analysis on ${h}: prove the goal once assuming ${P(T.left)}, once assuming ${P(T.right)}` });
    }
  }
  if (G.tag !== 'Empty') out.push({ tactic: { kind: 'exfalso' }, rule: '⊥E', label: 'prove ⊥ instead (from a contradiction, anything follows)' });
  if (classical && G.tag !== 'Empty') {
    let k = 'k';
    for (let i = 2; used.has(k); i++) k = `k${i}`;
    out.push({ tactic: { kind: 'raa', name: k }, rule: 'RAA', label: `by contradiction: assume ¬${P(G).includes(' ') ? `(${P(G)})` : P(G)} (call it ${k}), and derive ⊥` });
  }
  return out;
}

/** Apply a tactic to an open goal: sets its children (the new goals). Returns false if it doesn't apply. */
export function applyTactic(n: ProofNode, t: Tactic): boolean {
  const G = n.goal, ctx = n.ctx;
  const goal = (goal: Type, extra: Ctx = []): ProofNode => newProof(goal, [...ctx, ...extra]);
  let kids: ProofNode[];
  switch (t.kind) {
    case 'intro': if (G.tag !== 'Arrow') return false; kids = [goal(G.to, [[t.name, G.from]])]; break;
    case 'split': if (G.tag !== 'Prod') return false; kids = [goal(G.left), goal(G.right)]; break;
    case 'left': if (G.tag !== 'Sum') return false; kids = [goal(G.left)]; break;
    case 'right': if (G.tag !== 'Sum') return false; kids = [goal(G.right)]; break;
    case 'trivial': if (G.tag !== 'Unit') return false; kids = []; break;
    case 'exfalso': kids = [goal(Empty)]; break;
    case 'raa': if (G.tag === 'Empty') return false; kids = [goal(Empty, [[t.name, arrow(G, Empty)]])]; break;
    default: {
      const T = lookup(ctx, t.hyp);
      if (!T) return false;
      switch (t.kind) {
        case 'exact': if (!typeEq(T, G)) return false; kids = []; break;
        case 'absurd': if (T.tag !== 'Empty') return false; kids = []; break;
        case 'apply': { const args = premisesFor(T, G); if (!args) return false; kids = args.map((A) => goal(A)); break; }
        case 'have': if (T.tag !== 'Arrow') return false; kids = [goal(T.from), goal(G, [[t.name, T.to]])]; break;
        case 'destruct': if (T.tag !== 'Prod') return false; kids = [goal(G, [[t.names[0], T.left], [t.names[1], T.right]])]; break;
        case 'cases': if (T.tag !== 'Sum') return false; kids = [goal(G, [[t.names[0], T.left]]), goal(G, [[t.names[1], T.right]])]; break;
      }
    }
  }
  n.tactic = t;
  n.children = kids;
  return true;
}

export function undoTactic(n: ProofNode) { n.tactic = null; n.children = []; }

export function openGoals(n: ProofNode, out: ProofNode[] = []): ProofNode[] {
  if (!n.tactic) out.push(n);
  for (const c of n.children) openGoals(c, out);
  return out;
}

export const isComplete = (n: ProofNode) => openGoals(n).length === 0;

/** The proof term; open goals are holes, printed ?1, ?2, … in the order of `openGoals`. */
export function proofTerm(root: ProofNode): Term {
  const holes = openGoals(root);
  const go = (n: ProofNode): Term => {
    const t = n.tactic, k = n.children.map(go);
    if (!t) return v(`?${holes.indexOf(n) + 1}`);
    const G = n.goal;
    switch (t.kind) {
      case 'intro': return { tag: 'Lam', param: t.name, ann: (G as Type & { tag: 'Arrow' }).from, body: k[0] };
      case 'split': return { tag: 'Pair', fst: k[0], snd: k[1] };
      case 'left': return { tag: 'Inl', arg: k[0], ann: G };
      case 'right': return { tag: 'Inr', arg: k[0], ann: G };
      case 'trivial': return { tag: 'Unit' };
      case 'exfalso': return { tag: 'Absurd', arg: k[0], ann: G };
      case 'raa': return { tag: 'CallCC', arg: { tag: 'Lam', param: t.name, ann: arrow(G, Empty), body: { tag: 'Absurd', arg: k[0], ann: G } } };
      case 'exact': return v(t.hyp);
      case 'absurd': return { tag: 'Absurd', arg: v(t.hyp), ann: G };
      case 'apply': return app(v(t.hyp), ...k);
      case 'have': return { tag: 'Let', name: t.name, value: app(v(t.hyp), k[0]), body: k[1] };
      case 'destruct':
        return { tag: 'Let', name: t.names[0], value: { tag: 'Fst', arg: v(t.hyp) }, body: { tag: 'Let', name: t.names[1], value: { tag: 'Snd', arg: v(t.hyp) }, body: k[0] } };
      case 'cases': return { tag: 'Case', scrut: v(t.hyp), lx: t.names[0], left: k[0], rx: t.names[1], right: k[1] };
    }
  };
  return go(root);
}

/** The natural deduction rule of a tactic, with the hypothesis it uses. */
export function ruleOf(t: Tactic): string {
  switch (t.kind) {
    case 'intro': return '→I';
    case 'split': return '∧I';
    case 'left': return '∨I₁';
    case 'right': return '∨I₂';
    case 'trivial': return '⊤I';
    case 'exfalso': return '⊥E';
    case 'raa': return 'RAA';
    case 'exact': return t.hyp;
    case 'absurd': return `⊥E ${t.hyp}`;
    case 'apply': case 'have': return `→E ${t.hyp}`;
    case 'destruct': return `∧E ${t.hyp}`;
    case 'cases': return `∨E ${t.hyp}`;
  }
}

// ---------- automatic proof ----------

const provableHere = (n: ProofNode) => provable(n.ctx.map(([, T]) => T), n.goal);
const inCtx = (ctx: Ctx, T: Type) => ctx.some(([, U]) => typeEq(U, T));

/** Is the goal a classical consequence of the hypotheses (truth tables)? */
export const classicalHere = (n: ProofNode) => {
  const T = n.ctx.reduceRight<Type>((G, [, H]) => arrow(H, G), n.goal), k = key(T);
  let r = classicalCache.get(k);
  if (r === undefined) { r = classicallyValid(T); if (classicalCache.size > 20000) classicalCache.clear(); classicalCache.set(k, r); }
  return r;
};
const classicalCache = new Map<string, boolean>();

/**
 * Prove an open goal automatically, if it is provable. Tactics are tried in a fixed
 * order (the ones that never lose provability first), and a tactic is only kept if
 * G4ip says all its new goals are still provable. The search is by iterative
 * deepening, so the proof found is one of the shallowest. Mutates the tree; on
 * failure, `n` is left open.
 */
export function autoProve(n: ProofNode, taken: Set<string> = namesIn(n), depth = 0, classical = false): boolean {
  void depth;
  for (let max = 1; max <= 30; max++) {
    const names = new Set(taken);
    if (search(n, names, 0, max, classical)) { for (const x of names) taken.add(x); return true; }
  }
  return false;
}

function search(n: ProofNode, taken: Set<string>, depth: number, max: number, classical: boolean): boolean {
  if (depth >= max) return false;
  // Classically, a goal that is not intuitionistically provable can be argued by contradiction
  // (RAA). By Glivenko's theorem, Γ, ¬G ⊢ ⊥ is then intuitionistically provable whenever G is a
  // classical consequence of Γ, so RAA is needed at most once on each branch.
  const intu = provableHere(n);
  if (!intu && !(classical && classicalHere(n))) return false;
  const ok = (c: ProofNode) => provableHere(c) || (classical && classicalHere(c));
  const order = ['exact', 'absurd', 'trivial', 'intro', 'destruct', 'split', 'apply', 'cases', 'left', 'right', 'have', 'exfalso', 'raa'];
  const opts = tacticsFor(n, taken, classical && !intu).sort((a, b) => order.indexOf(a.tactic.kind) - order.indexOf(b.tactic.kind));
  for (const opt of opts) {
    const t = opt.tactic;
    // skip tactics that add nothing new, to avoid going round in circles
    if (t.kind === 'have') { const T = lookup(n.ctx, t.hyp)!; if (inCtx(n.ctx, (T as Type & { tag: 'Arrow' }).to)) continue; }
    if (t.kind === 'destruct') { const T = lookup(n.ctx, t.hyp) as Type & { tag: 'Prod' }; if (inCtx(n.ctx, T.left) && inCtx(n.ctx, T.right)) continue; }
    if (t.kind === 'cases') { const T = lookup(n.ctx, t.hyp) as Type & { tag: 'Sum' }; if (inCtx(n.ctx, T.left) || inCtx(n.ctx, T.right)) continue; }
    if (t.kind === 'exfalso' && n.goal.tag === 'Empty') continue;
    if (!applyTactic(n, t)) continue;
    if (n.children.every(ok)) {
      const before = new Set(taken);
      for (const [x] of n.children.flatMap((c) => c.ctx)) taken.add(x);
      const next = classical && t.kind !== 'raa';
      if (n.children.every((c) => search(c, taken, depth + 1, max, next))) return true;
      taken.clear(); for (const x of before) taken.add(x);
    }
    undoTactic(n);
  }
  return false;
}

function clone(n: ProofNode): ProofNode {
  return { ctx: n.ctx, goal: n.goal, tactic: n.tactic, children: n.children.map(clone) };
}

/** The tactic the automatic prover would use first on this goal, or null if the goal is not provable. */
export function hintFor(n: ProofNode, taken: ReadonlySet<string>, classical = false): TacticOption | null {
  const c = clone(n);
  if (!autoProve(c, new Set(taken), 0, classical)) return null;
  return tacticsFor(n, taken, classical).find((o) => JSON.stringify(o.tactic) === JSON.stringify(c.tactic)) ?? null;
}
