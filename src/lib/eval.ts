// Small-step evaluation, one named rule at a time.
//
// Rule names follow Pierce's Types and Programming Languages: computation rules
// (E-AppAbs, E-IfTrue, …) do the work; congruence rules (E-App1, E-If, …) say where
// in the term the next step happens. A step is reported with the chain of rules
// that justify it, outermost first, e.g. [E-App1, E-AppAbs].

import { type Bugs, NO_BUGS } from './bugs';
import { DYN, ground, isGround } from './consistency';
import { type Path, type Renaming, type Term, type Type, typeEq, allNames, alphaEq, erase, children, numeralValue, replaceAt, size, subst, substTyInTerm, subtermAt } from './syntax';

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
  /** Chapter 13: the store after this step, when the program uses references. */
  store?: Store;
}

/** Chapter 13: the store μ, the contents of the cells l₀, l₁, …, all values. */
export type Store = readonly Term[];

/** Values: λ-abstractions, booleans, numerals, unit, and pairs, injections and records of values. */
export function isValue(t: Term): boolean {
  switch (t.tag) {
    case 'Lam': case 'TAbs': case 'True': case 'False': case 'Zero': case 'Unit': case 'PolyEq': case 'Loc': return true;
    case 'TApp': return t.fn.tag === 'PolyEq';
    case 'App': return isEqFn(t.fn) && isValue(t.arg);
    case 'Succ': return numeralValue(t) !== null;
    case 'Pair': return isValue(t.fst) && isValue(t.snd);
    case 'Inl': case 'Inr': case 'Pack': case 'Fold': return isValue(t.arg);
    case 'Record': return t.fields.every((f) => isValue(f.term));
    // chapter 15: a value of type ? is a value tagged with its ground type; a function cast is a wrapped function
    case 'Cast': return isValue(t.arg) && ((t.to.tag === 'Dyn' && isGround(t.from)) || (t.from.tag === 'Arrow' && t.to.tag === 'Arrow' && !typeEq(t.from, t.to)));
    default: return false;
  }
}

/** `eq` or `eq [T]`: the primitive equality, waiting for its arguments (chapter 10). */
const isEqFn = (t: Term) => t.tag === 'PolyEq' || (t.tag === 'TApp' && t.fn.tag === 'PolyEq');

/** Structural equality of two values, as `eq` computes it. Functions are compared by their code. */
function sameValue(a: Term, b: Term): boolean {
  return alphaEq(erase(a), erase(b));
}

interface Found {
  rules: string[]; path: Path; reduct: Term; renamings: Renaming[]; unfolded?: string; control?: 'capture' | 'abort';
  /** Chapter 13: a step that changes the store: a new cell holding a value, or a new value in cell n. */
  effect?: { alloc: Term } | { write: number; value: Term };
}

/** A path from the root, as a linked list from the current node up (cheap to extend). */
type PathList = { i: number; up: PathList } | null;
const toPath = (p: PathList): Path => { const out: number[] = []; for (; p; p = p.up) out.push(p.i); return out.reverse(); };

/** How many enclosing λs bind each name (mutated on the way down and restored on the way up). */
type Bound = Map<string, number>;

function beta(fn: Term & { tag: 'Lam' }, arg: Term): { reduct: Term; renamings: Renaming[] } {
  const renamings: Renaming[] = [];
  return { reduct: subst(fn.body, fn.param, arg, renamings), renamings };
}

function find(t: Term, strategy: Strategy, defs: Defs, path: PathList, bound: Bound, bugs: Bugs, store: Store): Found | null {
  const here = (rule: string, reduct: Term, renamings: Renaming[] = []): Found => ({ rules: [rule], path: toPath(path), reduct, renamings });
  const under = (rule: string, i: number): Found | null => {
    const r = find(children(t)[i], strategy, defs, { i, up: path }, bound, bugs, store);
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
    case 'True': case 'False': case 'Zero': case 'Unit': case 'PolyEq': case 'Loc':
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
          if (bugs.has('app-by-name') && fn.tag === 'Lam') return contract();
          if (!isValue(arg)) return under('E-App2', 1);
          if (fn.tag === 'App' && isEqFn(fn.fn)) return here('E-Eq', sameValue(fn.arg, arg) ? { tag: 'True' } : { tag: 'False' });
          // chapter 15: (⟨A' → B' ⇐ A → B⟩ f) v → ⟨B' ⇐ B⟩ (f (⟨A ⇐ A'⟩ v))
          if (fn.tag === 'Cast' && fn.from.tag === 'Arrow' && fn.to.tag === 'Arrow') {
            const { from: F, to: G, label } = fn;
            return here('E-AppCast', { tag: 'Cast', from: F.to, to: G.to, label, arg: { tag: 'App', fn: fn.arg, arg: { tag: 'Cast', from: G.from, to: F.from, label, arg } } });
          }
          return fn.tag === 'Lam' ? contract() : null;
        case 'cbn':
          if (fn.tag === 'App' && isEqFn(fn.fn)) {
            if (!isValue(fn.arg)) return under('E-App1', 0);
            if (!isValue(arg)) return under('E-App2', 1);
            return here('E-Eq', sameValue(fn.arg, arg) ? { tag: 'True' } : { tag: 'False' });
          }
          return fn.tag === 'Lam' ? contract() : under('E-App1', 0);
        case 'normal':
          if (fn.tag === 'App' && isEqFn(fn.fn) && isValue(fn.arg) && isValue(arg)) return here('E-Eq', sameValue(fn.arg, arg) ? { tag: 'True' } : { tag: 'False' });
          return fn.tag === 'Lam' ? contract() : under('E-App1', 0) ?? under('E-App2', 1);
        case 'applicative':
          return under('E-App1', 0) ?? under('E-App2', 1) ?? (fn.tag === 'Lam' ? contract()
            : fn.tag === 'App' && isEqFn(fn.fn) && isValue(fn.arg) && isValue(arg) ? here('E-Eq', sameValue(fn.arg, arg) ? { tag: 'True' } : { tag: 'False' }) : null);
      }
      return null;
    }
    case 'If': {
      const swap = bugs.has('if-swapped');
      if (t.cond.tag === 'True') return here('E-IfTrue', swap ? t.else : t.then);
      if (t.cond.tag === 'False') return here('E-IfFalse', swap ? t.then : t.else);
      return under('E-If', 0) ?? (full ? under('E-If2', 1) ?? under('E-If3', 2) : null);
    }
    case 'Succ':
      return under('E-Succ', 0);
    case 'Pred': {
      if (t.arg.tag === 'Zero') return bugs.has('no-pred-zero') ? null : here('E-PredZero', t.arg);
      if (t.arg.tag === 'Succ' && numeralValue(t.arg.arg) !== null) return here('E-PredSucc', t.arg.arg);
      return under('E-Pred', 0);
    }
    case 'IsZero': {
      if (t.arg.tag === 'Zero') return here('E-IszeroZero', { tag: 'True' });
      if (t.arg.tag === 'Succ' && numeralValue(t.arg.arg) !== null) return here('E-IszeroSucc', { tag: 'False' });
      return under('E-IsZero', 0);
    }

    // chapter 4: data, let, fix. Always evaluated left to right, by value.
    case 'Pair':
      return !isValue(t.fst) ? under('E-Pair1', 0) : under('E-Pair2', 1);
    case 'Fst': case 'Snd': {
      const first = t.tag === 'Fst';
      if (t.arg.tag === 'Pair' && isValue(t.arg)) {
        const pick = first && !bugs.has('fst-returns-snd') ? t.arg.fst : t.arg.snd;
        return here(first ? 'E-PairBeta1' : 'E-PairBeta2', pick);
      }
      return under(first ? 'E-Proj1' : 'E-Proj2', 0);
    }
    case 'Inl': case 'Inr':
      return under(t.tag === 'Inl' ? 'E-Inl' : 'E-Inr', 0);
    case 'Case': {
      const s = t.scrut;
      if ((s.tag === 'Inl' || s.tag === 'Inr') && isValue(s)) {
        const renamings: Renaming[] = [];
        const reduct = s.tag === 'Inl' ? subst(t.left, t.lx, s.arg, renamings) : subst(t.right, t.rx, s.arg, renamings);
        return here(s.tag === 'Inl' ? 'E-CaseInl' : 'E-CaseInr', reduct, renamings);
      }
      return under('E-Case', 0);
    }
    case 'Record': {
      const i = t.fields.findIndex((f) => !isValue(f.term));
      return i < 0 ? null : under('E-Rcd', i);
    }
    case 'Proj': {
      if (t.arg.tag === 'Record' && isValue(t.arg)) {
        const f = t.arg.fields.find((f) => f.label === t.label);
        return f ? here('E-ProjRcd', f.term) : null;
      }
      return under('E-Proj', 0);
    }
    case 'Let': {
      if (isValue(t.value)) {
        const renamings: Renaming[] = [];
        return here('E-LetV', subst(t.body, t.name, t.value, renamings), renamings);
      }
      return under('E-Let', 0);
    }
    case 'Absurd':
      return under('E-Absurd', 0); // no value has type Empty, so there is no computation rule
    // chapter 7: control. These two rules look at the whole term, not just the redex: see `step`.
    case 'CallCC':
      if (!isValue(t.arg)) return under('E-CallCC1', 0);
      return { ...here('E-CallCC', t), control: 'capture' };
    case 'Abort':
      return { ...here('E-Abort', t.arg), control: 'abort' };
    // chapter 9: System F. Λ is a value, like λ; a type application runs once its function is a Λ.
    case 'TAbs':
      return full ? under('E-TAbs', 0) : null;
    case 'TApp':
      if (t.fn.tag === 'TAbs') return here('E-TAppTAbs', substTyInTerm(t.fn.body, t.fn.param, t.arg));
      return under('E-TApp', 0);
    // chapter 11: a package is a value once its implementation is; opening one substitutes the witness type
    case 'Pack':
      return under('E-Pack', 0);
    case 'Unpack': {
      const p = t.value;
      if (p.tag === 'Pack' && isValue(p)) {
        const renamings: Renaming[] = [];
        return here('E-UnpackPack', subst(substTyInTerm(t.body, t.tyName, p.witness), t.name, p.arg, renamings), renamings);
      }
      return under('E-Unpack', 0) ?? (full ? under('E-Unpack2', 1) : null);
    }
    // chapter 13: ascription disappears at run time; references read and write the store
    case 'Ascribe':
      return isValue(t.arg) ? here('E-Ascribe', t.arg) : under('E-Ascribe1', 0);
    case 'Ref':
      if (!isValue(t.arg)) return under('E-Ref', 0);
      return { ...here('E-RefV', { tag: 'Loc', n: store.length, ...(t.ann ? { ann: t.ann } : {}) }), effect: { alloc: t.arg } };
    case 'Deref':
      if (t.arg.tag === 'Loc') return t.arg.n < store.length ? here('E-DerefLoc', store[t.arg.n]) : null;
      return under('E-Deref', 0);
    case 'Assign':
      if (!isValue(t.target)) return under('E-Assign1', 0);
      if (!isValue(t.value)) return under('E-Assign2', 1);
      if (t.target.tag !== 'Loc' || t.target.n >= store.length) return null;
      return { ...here('E-Assign', { tag: 'Unit' }), effect: { write: t.target.n, value: t.value } };
    // chapter 14: fold is a constructor, unfold its eliminator
    case 'Fold':
      return under('E-Fold', 0);
    case 'Unfold':
      if (t.arg.tag === 'Fold' && isValue(t.arg)) return here('E-UnfoldFold', t.arg.arg);
      return under('E-Unfold', 0);
    // chapter 15: casts (Siek, Wadler and others' cast calculus)
    case 'Cast': return castStep(t, here, under);
    case 'Blame':
      // E[blame ℓ] → blame ℓ: the whole program stops
      return path ? { ...here('E-Blame', t), control: 'abort' } : null;
    case 'Fix': {
      const f = t.arg;
      if (f.tag === 'Lam') {
        const renamings: Renaming[] = [];
        return here('E-FixBeta', subst(f.body, f.param, t, renamings), renamings);
      }
      return under('E-Fix', 0);
    }
  }
}

/** One step of a cast ⟨B ⇐ A⟩ v. */
function castStep(t: Term & { tag: 'Cast' }, here: (rule: string, reduct: Term) => Found, under: (rule: string, i: number) => Found | null): Found | null {
  const { arg: v, from: A, to: B, label } = t;
  if (!isValue(v)) return under('E-Cast', 0);
  const cast = (arg: Term, from: Type, to: Type): Term => typeEq(from, to) ? arg : { tag: 'Cast', arg, from, to, label };
  if (typeEq(A, B)) return here('E-CastId', v);
  if (B.tag === 'Dyn') {
    if (isGround(A)) return null; // a value of type ?
    // ⟨? ⇐ A⟩ v → ⟨? ⇐ G⟩ ⟨G ⇐ A⟩ v, where G is A's ground type
    const G = ground(A);
    return here('E-Ground', cast(cast(v, A, G), G, DYN));
  }
  if (A.tag === 'Dyn') {
    // v is ⟨? ⇐ G⟩ w, a value tagged with its ground type G
    if (v.tag !== 'Cast' || v.to.tag !== 'Dyn') return null;
    const G = v.from, H = ground(B);
    if (!typeEq(G, H)) return here('E-CastFail', { tag: 'Blame', label, ann: B });
    // the tags agree: take the tag off, then cast to B if B is more than its ground type
    return here(typeEq(H, B) ? 'E-Collapse' : 'E-Expand', cast(v.arg, G, B));
  }
  if (A.tag === 'Arrow' && B.tag === 'Arrow') return null; // a wrapped function, waiting for an argument
  if (A.tag === 'Prod' && B.tag === 'Prod' && v.tag === 'Pair') {
    return here('E-CastPair', { tag: 'Pair', fst: cast(v.fst, A.left, B.left), snd: cast(v.snd, A.right, B.right) });
  }
  if (A.tag === 'Sum' && B.tag === 'Sum' && (v.tag === 'Inl' || v.tag === 'Inr')) {
    const left = v.tag === 'Inl';
    return here('E-CastSum', { tag: v.tag, arg: cast(v.arg, left ? A.left : A.right, left ? B.left : B.right), ann: B });
  }
  if (A.tag === 'Record' && B.tag === 'Record' && v.tag === 'Record') {
    return here('E-CastRcd', { tag: 'Record', fields: v.fields.map((f, i) => ({ label: f.label, term: cast(f.term, A.fields[i].type, B.fields[i].type) })) });
  }
  return null;
}

/** One step of evaluation, or null if no rule applies (a value, a normal form, or a stuck term). */
export function step(t: Term, strategy: Strategy, defs: Defs = new Map(), bugs: Bugs = NO_BUGS, store?: Store): Step | null {
  const f = find(t, strategy, defs, null, new Map(), bugs, store ?? []);
  if (!f) return null;
  if (f.effect) {
    const mu = [...(store ?? [])];
    if ('alloc' in f.effect) mu.push(f.effect.alloc); else mu[f.effect.write] = f.effect.value;
    return { rules: f.rules, path: f.path, before: t, after: replaceAt(t, f.path, f.reduct), renamings: [], store: mu };
  }
  if (f.control === 'abort') {
    // E[abort t] → t: the rest of the computation is thrown away
    return { rules: f.rules, path: f.path, before: t, after: f.reduct, renamings: [] };
  }
  if (f.control === 'capture') {
    // E[callcc v] → E[v (λx. abort E[x])]: the context E is packaged as a function
    const v = (subtermAt(t, f.path) as Term & { tag: 'CallCC' }).arg;
    const used = allNames(t);
    let x = 'x';
    for (let i = 1; used.has(x) || defs.has(x); i++) x = `x${i}`;
    const kt: Type | null = v.tag === 'Lam' && v.ann?.tag === 'Arrow' ? v.ann : null;
    const k: Term = { tag: 'Lam', param: x, ann: kt ? kt.from : null, body: { tag: 'Abort', arg: replaceAt(t, f.path, { tag: 'Var', name: x }), ann: kt ? kt.to : { tag: 'Empty' } } };
    return { rules: f.rules, path: f.path, before: t, after: replaceAt(t, f.path, { tag: 'App', fn: v, arg: k }), renamings: [] };
  }
  return { rules: f.rules, path: f.path, before: t, after: replaceAt(t, f.path, f.reduct), renamings: f.renamings, unfolded: f.unfolded, ...(store?.length ? { store } : {}) };
}

/**
 * - `value`: evaluation reached a value (weak strategies).
 * - `normal`: evaluation reached a normal form (full strategies).
 * - `stuck`: no rule applies, but this is not an answer: the program went wrong.
 * - `diverged`: still running after the step limit.
 * - `too-big`: the term grew past the size limit.
 * - `blame`: a cast failed (chapter 15): the program stopped, and says which cast is to blame.
 */
export type Outcome = 'value' | 'normal' | 'stuck' | 'diverged' | 'too-big' | 'blame';

export interface Run {
  steps: Step[];
  final: Term;
  outcome: Outcome;
  /** Where the term is stuck, when outcome is `stuck`. */
  stuckAt?: Path;
  /** Chapter 13: the final store, when the program used references. */
  store?: Store;
}

export interface RunOptions {
  maxSteps?: number;
  /** Give up when the term has more nodes than this. */
  maxSize?: number;
  /** Give up when the sizes of all the terms seen so far add up to more than this (bounds time and memory). */
  maxWork?: number;
  /** Deliberately wrong evaluation rules (chapter 4). */
  bugs?: Bugs;
}

export function run(t: Term, strategy: Strategy, defs: Defs = new Map(), opts: RunOptions = {}): Run {
  const maxSteps = opts.maxSteps ?? 5000, maxSize = opts.maxSize ?? 5000, maxWork = opts.maxWork ?? 2_000_000;
  const steps: Step[] = [];
  let cur = t, work = 0, store: Store = [];
  const mu = () => store.length ? { store } : {};
  for (;;) {
    if (steps.length >= maxSteps) return { steps, final: cur, outcome: 'diverged', ...mu() };
    const n = size(cur) + store.reduce((k, v) => k + size(v), 0);
    if (n > maxSize) return { steps, final: cur, outcome: 'too-big', ...mu() };
    work += n;
    if (work > maxWork) return { steps, final: cur, outcome: 'diverged', ...mu() };
    const s = step(cur, strategy, defs, opts.bugs, store);
    if (!s) break;
    steps.push(s);
    cur = s.after;
    if (s.store) store = s.store;
  }
  if (isFull(strategy)) {
    const stuckAt = findStuck(cur, [], opts.bugs);
    return stuckAt ? { steps, final: cur, outcome: 'stuck', stuckAt, ...mu() } : { steps, final: cur, outcome: 'normal', ...mu() };
  }
  if (cur.tag === 'Blame') return { steps, final: cur, outcome: 'blame', ...mu() };
  // Weak strategies don't look under λ: a value is an answer, whatever its body contains.
  if (isValue(cur)) return { steps, final: cur, outcome: 'value', ...mu() };
  return { steps, final: cur, outcome: 'stuck', stuckAt: findStuck(cur, [], opts.bugs) ?? [], ...mu() };
}

/**
 * The first (leftmost-outermost) subterm that is "wrong": an operation applied to a value
 * of the wrong kind, like `succ true`, `if 0 then … else …` or `true 1`.
 */
export function findStuck(t: Term, path: Path = [], bugs: Bugs = NO_BUGS): Path | null {
  const wrongNat = (a: Term) => isValue(a) && numeralValue(a) === null; // a value that is not a number
  switch (t.tag) {
    case 'If':
      if (isValue(t.cond) && t.cond.tag !== 'True' && t.cond.tag !== 'False') return path;
      break;
    case 'Succ': case 'Pred': case 'IsZero':
      if (wrongNat(t.arg)) return path;
      if (t.tag === 'Pred' && t.arg.tag === 'Zero' && bugs.has('no-pred-zero')) return path;
      break;
    case 'App':
      if (isValue(t.fn) && t.fn.tag !== 'Lam' && t.fn.tag !== 'Cast' && !isEqFn(t.fn) && !(t.fn.tag === 'App' && isEqFn(t.fn.fn))) return path;
      break;
    case 'TApp':
      if (isValue(t.fn) && t.fn.tag !== 'TAbs' && t.fn.tag !== 'PolyEq') return path;
      break;
    case 'Fst': case 'Snd':
      if (isValue(t.arg) && t.arg.tag !== 'Pair') return path;
      break;
    case 'Case':
      if (isValue(t.scrut) && t.scrut.tag !== 'Inl' && t.scrut.tag !== 'Inr') return path;
      break;
    case 'Proj':
      if (isValue(t.arg) && (t.arg.tag !== 'Record' || !t.arg.fields.some((f) => f.label === t.label))) return path;
      break;
    case 'Fix':
      if (isValue(t.arg) && t.arg.tag !== 'Lam') return path;
      break;
    case 'Unpack':
      if (isValue(t.value) && t.value.tag !== 'Pack') return path;
      break;
    case 'Deref':
      if (isValue(t.arg) && t.arg.tag !== 'Loc') return path;
      break;
    case 'Unfold':
      if (isValue(t.arg) && t.arg.tag !== 'Fold') return path;
      break;
    case 'Assign':
      if (isValue(t.target) && isValue(t.value) && t.target.tag !== 'Loc') return path;
      break;
  }
  const kids = children(t);
  for (let i = 0; i < kids.length; i++) {
    const p = findStuck(kids[i], [...path, i], bugs);
    if (p) return p;
  }
  return null;
}

/** Evaluate to the end and return the final term (for tests and decoding). */
export function evaluate(t: Term, strategy: Strategy = 'cbv', defs: Defs = new Map(), opts?: RunOptions): Term {
  return run(t, strategy, defs, opts).final;
}

