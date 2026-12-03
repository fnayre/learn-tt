// Small-step evaluation, one named rule at a time.
//
// Rule names follow Pierce's Types and Programming Languages: computation rules
// (E-AppAbs, E-IfTrue, …) do the work; congruence rules (E-App1, E-If, …) say where
// in the term the next step happens. A step is reported with the chain of rules
// that justify it, outermost first, e.g. [E-App1, E-AppAbs].

import { type Path, type Renaming, type Term, children, numeralValue, replaceAt, size, subst } from './syntax';

/**
 * - `cbv`: call-by-value. Arguments are evaluated before the call; no evaluation under λ.
 * - `cbn`: call-by-name. Arguments are passed unevaluated; no evaluation under λ.
 * - `normal`: normal order. The leftmost-outermost redex, also under λ; finds the normal form if there is one.
 * - `applicative`: applicative order. The leftmost-innermost redex, also under λ.
 */
export type Strategy = 'cbv' | 'cbn' | 'normal' | 'applicative';

export const STRATEGIES: { id: Strategy; name: string }[] = [
  { id: 'cbv', name: 'call-by-value' },
  { id: 'cbn', name: 'call-by-name' },
  { id: 'normal', name: 'normal order' },
  { id: 'applicative', name: 'applicative order' },
];

export const isFull = (s: Strategy) => s === 'normal' || s === 'applicative';

export type Defs = ReadonlyMap<string, Term>;

export interface Step {
  /** The rules justifying this step, outermost first; the last one is a computation rule. */
  rules: string[];
  /** Where the redex is, in `before`. */
  path: Path;
  before: Term;
  after: Term;
  /** Bound variables renamed during substitution, to avoid capture. */
  renamings: Renaming[];
  /** For δ-steps: the definition unfolded. */
  unfolded?: string;
}

/** Values: λ-abstractions, booleans and numerals. */
export function isValue(t: Term): boolean {
  return t.tag === 'Lam' || t.tag === 'True' || t.tag === 'False' || numeralValue(t) !== null;
}

interface Found { rules: string[]; path: Path; reduct: Term; renamings: Renaming[]; unfolded?: string }

/** A path from the root, as a linked list from the current node up (cheap to extend). */
type PathList = { i: number; up: PathList } | null;
const toPath = (p: PathList): Path => { const out: number[] = []; for (; p; p = p.up) out.push(p.i); return out.reverse(); };

/** How many enclosing λs bind each name (mutated on the way down and restored on the way up). */
type Bound = Map<string, number>;

function beta(fn: Term & { tag: 'Lam' }, arg: Term): { reduct: Term; renamings: Renaming[] } {
  const renamings: Renaming[] = [];
  return { reduct: subst(fn.body, fn.param, arg, renamings), renamings };
}

function find(t: Term, strategy: Strategy, defs: Defs, path: PathList, bound: Bound): Found | null {
  const here = (rule: string, reduct: Term, renamings: Renaming[] = []): Found => ({ rules: [rule], path: toPath(path), reduct, renamings });
  const under = (rule: string, i: number): Found | null => {
    const r = find(children(t)[i], strategy, defs, { i, up: path }, bound);
    if (r) r.rules.unshift(rule);
    return r;
  };
  const full = isFull(strategy);

  switch (t.tag) {
    case 'Var': {
      const d = !bound.get(t.name) ? defs.get(t.name) : undefined;
      return d ? { ...here('δ', d), unfolded: t.name } : null;
    }
    case 'Lam': {
      if (!full) return null;
      bound.set(t.param, (bound.get(t.param) ?? 0) + 1);
      const r = under('E-Abs', 0);
      bound.set(t.param, bound.get(t.param)! - 1);
      return r;
    }
    case 'True': case 'False': case 'Zero':
      return null;
    case 'App': {
      const { fn, arg } = t;
      const betaRule = strategy === 'cbv' ? 'E-AppAbs' : 'β';
      const contract = () => {
        const { reduct, renamings } = beta(fn as Term & { tag: 'Lam' }, arg);
        return here(betaRule, reduct, renamings);
      };
      switch (strategy) {
        case 'cbv':
          if (!isValue(fn)) return under('E-App1', 0);
          if (!isValue(arg)) return under('E-App2', 1);
          return fn.tag === 'Lam' ? contract() : null;
        case 'cbn':
          return fn.tag === 'Lam' ? contract() : under('E-App1', 0);
        case 'normal':
          return fn.tag === 'Lam' ? contract() : under('E-App1', 0) ?? under('E-App2', 1);
        case 'applicative':
          return under('E-App1', 0) ?? under('E-App2', 1) ?? (fn.tag === 'Lam' ? contract() : null);
      }
      return null;
    }
    case 'If': {
      if (t.cond.tag === 'True') return here('E-IfTrue', t.then);
      if (t.cond.tag === 'False') return here('E-IfFalse', t.else);
      return under('E-If', 0) ?? (full ? under('E-If2', 1) ?? under('E-If3', 2) : null);
    }
    case 'Succ':
      return under('E-Succ', 0);
    case 'Pred': {
      if (t.arg.tag === 'Zero') return here('E-PredZero', t.arg);
      if (t.arg.tag === 'Succ' && numeralValue(t.arg.arg) !== null) return here('E-PredSucc', t.arg.arg);
      return under('E-Pred', 0);
    }
    case 'IsZero': {
      if (t.arg.tag === 'Zero') return here('E-IszeroZero', { tag: 'True' });
      if (t.arg.tag === 'Succ' && numeralValue(t.arg.arg) !== null) return here('E-IszeroSucc', { tag: 'False' });
      return under('E-IsZero', 0);
    }
  }
}

/** One step of evaluation, or null if no rule applies (a value, a normal form, or a stuck term). */
export function step(t: Term, strategy: Strategy, defs: Defs = new Map()): Step | null {
  const f = find(t, strategy, defs, null, new Map());
  if (!f) return null;
  return { rules: f.rules, path: f.path, before: t, after: replaceAt(t, f.path, f.reduct), renamings: f.renamings, unfolded: f.unfolded };
}

/**
 * - `value`: evaluation reached a value (weak strategies).
 * - `normal`: evaluation reached a normal form (full strategies).
 * - `stuck`: no rule applies, but this is not an answer: the program went wrong.
 * - `diverged`: still running after the step limit.
 * - `too-big`: the term grew past the size limit.
 */
export type Outcome = 'value' | 'normal' | 'stuck' | 'diverged' | 'too-big';

export interface Run {
  steps: Step[];
  final: Term;
  outcome: Outcome;
  /** Where the term is stuck, when outcome is `stuck`. */
  stuckAt?: Path;
}

export interface RunOptions {
  maxSteps?: number;
  /** Give up when the term has more nodes than this. */
  maxSize?: number;
  /** Give up when the sizes of all the terms seen so far add up to more than this (bounds time and memory). */
  maxWork?: number;
}

export function run(t: Term, strategy: Strategy, defs: Defs = new Map(), opts: RunOptions = {}): Run {
  const maxSteps = opts.maxSteps ?? 5000, maxSize = opts.maxSize ?? 5000, maxWork = opts.maxWork ?? 2_000_000;
  const steps: Step[] = [];
  let cur = t, work = 0;
  for (;;) {
    if (steps.length >= maxSteps) return { steps, final: cur, outcome: 'diverged' };
    const n = size(cur);
    if (n > maxSize) return { steps, final: cur, outcome: 'too-big' };
    work += n;
    if (work > maxWork) return { steps, final: cur, outcome: 'diverged' };
    const s = step(cur, strategy, defs);
    if (!s) break;
    steps.push(s);
    cur = s.after;
  }
  if (isFull(strategy)) {
    const stuckAt = findStuck(cur);
    return stuckAt ? { steps, final: cur, outcome: 'stuck', stuckAt } : { steps, final: cur, outcome: 'normal' };
  }
  // Weak strategies don't look under λ: a value is an answer, whatever its body contains.
  if (isValue(cur)) return { steps, final: cur, outcome: 'value' };
  return { steps, final: cur, outcome: 'stuck', stuckAt: findStuck(cur) ?? [] };
}

/**
 * The first (leftmost-outermost) subterm that is "wrong": an operation applied to a value
 * of the wrong kind, like `succ true`, `if 0 then … else …` or `true 1`.
 */
export function findStuck(t: Term, path: Path = []): Path | null {
  const wrongNat = (a: Term) => isValue(a) && numeralValue(a) === null; // a value that is not a number
  switch (t.tag) {
    case 'If':
      if (isValue(t.cond) && t.cond.tag !== 'True' && t.cond.tag !== 'False') return path;
      break;
    case 'Succ': case 'Pred': case 'IsZero':
      if (wrongNat(t.arg)) return path;
      break;
    case 'App':
      if (isValue(t.fn) && t.fn.tag !== 'Lam') return path;
      break;
  }
  const kids = children(t);
  for (let i = 0; i < kids.length; i++) {
    const p = findStuck(kids[i], [...path, i]);
    if (p) return p;
  }
  return null;
}

/** Evaluate to the end and return the final term (for tests and decoding). */
export function evaluate(t: Term, strategy: Strategy = 'cbv', defs: Defs = new Map(), opts?: RunOptions): Term {
  return run(t, strategy, defs, opts).final;
}

