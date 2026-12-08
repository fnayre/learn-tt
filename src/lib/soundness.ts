// Checking type safety on one program, and searching for programs that break it.
//
// `audit` runs a program and checks both halves of type safety along the way:
// preservation (every term of the run has the starting type) and progress (the run
// doesn't end stuck). `search` generates random programs looking for a
// counterexample, and `shrink` makes one as small as it can. With the course's real
// rules, no counterexample exists; with a bug enabled (see bugs.ts), there may be one.

import { type Bugs, NO_BUGS } from './bugs';
import { type Run, run } from './eval';
import type { Program } from './parser';
import { type Ctx, checkProgram, firstError, typeOf } from './typecheck';
import { type Level, type Term, type Type, Bool, Nat, Unit, arrow, children, prod, replaceAt, size, subtermAt, sum, toSub, typeEq, v } from './syntax';
import { annotateRefs, checkProgramSub, isSubtype, typeOfSub } from './subtype';
import { printType } from './print';

export type Verdict =
  | 'ill-typed'     // the checker rejects the program: safety promises nothing
  | 'safe'          // well typed, and the run ended with a value, every term having the same type
  | 'preservation'  // a step changed the type (or made the term ill typed)
  | 'progress'      // the run ended stuck
  | 'unknown';      // no failure seen, but the run didn't finish

export interface Audit {
  verdict: Verdict;
  /** The program's type, under the (possibly buggy) checker. */
  type: Type | null;
  error?: string;
  run?: Run;
  /** The type of every term of the run, the start first; null where a term has no type. */
  types: (Type | null)[];
  /** Index (in `types`) of the first term whose type differs from the starting one. */
  brokenAt: number | null;
  /** Chapter 13: the first step after which the store no longer matches its typing (a cell holds a value of the wrong type). */
  storeError?: { at: number; message: string };
}

export const AUDIT_LIMITS = { maxSteps: 2000, maxSize: 4000, maxWork: 400_000 };

export function audit(prog: Program, bugs: Bugs = NO_BUGS, limits = AUDIT_LIMITS, level: Level = 'data'): Audit {
  if (level === 'sub') return auditSub(prog, bugs, limits);
  const checked = checkProgram(prog, bugs);
  const bad = checked.find((it) => !it.type);
  if (bad) return { verdict: 'ill-typed', type: null, error: firstError(bad.derivation)?.error ?? 'type error', types: [], brokenAt: null };
  if (!prog.main) return { verdict: 'ill-typed', type: null, error: 'the program has no final expression', types: [], brokenAt: null };
  const T = checked[checked.length - 1].type!;
  const globals = new Map(checked.filter((it) => it.name).map((it) => [it.name!, it.type]));
  const defs = new Map(prog.defs.map((d) => [d.name, d.term]));
  const r = run(prog.main.term, 'cbv', defs, { ...limits, bugs });
  const types: (Type | null)[] = [T];
  let brokenAt: number | null = null;
  for (const [i, s] of r.steps.entries()) {
    const U = typeOf(s.after, [], globals, bugs);
    types.push(U);
    if (brokenAt === null && !(U && typeEq(U, T))) brokenAt = i + 1;
  }
  const verdict: Verdict = brokenAt !== null ? 'preservation'
    : r.outcome === 'stuck' ? 'progress'
    : r.outcome === 'value' ? 'safe' : 'unknown';
  return { verdict, type: T, run: r, types, brokenAt };
}

/**
 * Chapter 13: with subtyping, preservation says that each term's type is a subtype of the
 * starting type (a step can make the type more precise), and that the store stays well typed:
 * each cell holds a value whose type is a subtype of the cell's.
 */
function auditSub(prog0: Program, bugs: Bugs, limits: typeof AUDIT_LIMITS): Audit {
  const checked = checkProgramSub(prog0, { bugs });
  const bad = checked.find((it) => !it.type);
  if (bad) return { verdict: 'ill-typed', type: null, error: firstError(bad.derivation)?.error ?? 'type error', types: [], brokenAt: null };
  if (!prog0.main) return { verdict: 'ill-typed', type: null, error: 'the program has no final expression', types: [], brokenAt: null };
  const prog = annotateRefs(prog0, checked);
  const T = checked[checked.length - 1].type!;
  const globals = new Map(checked.filter((it) => it.name).map((it) => [it.name!, it.type]));
  const defs = new Map(prog.defs.map((d) => [d.name, d.term]));
  const r = run(prog.main!.term, 'cbv', defs, { ...limits, bugs });
  const types: (Type | null)[] = [T];
  let brokenAt: number | null = null, storeError: Audit['storeError'];
  for (const [i, s] of r.steps.entries()) {
    const U = typeOfSub(s.after, [], globals, { bugs });
    types.push(U);
    if (brokenAt === null && !(U && isSubtype(U, T, [], { bugs }))) brokenAt = i + 1;
    if (!storeError && s.store) {
      for (const [n, val] of s.store.entries()) {
        const want = findCellType(s.after, n) ?? findCellTypeIn(s.store, n);
        if (!want) continue;
        const got = typeOfSub(val, [], globals, { bugs });
        if (!got || !isSubtype(got, want, [], { bugs })) {
          storeError = { at: i + 1, message: `the cell l${toSub(n)} has type ${printType(want)}, but now holds ${got ? `a value of type ${printType(got)}` : 'a value with no type'}` };
          break;
        }
      }
    }
  }
  if (storeError && (brokenAt === null || storeError.at < brokenAt)) brokenAt = storeError.at;
  const verdict: Verdict = brokenAt !== null ? 'preservation'
    : r.outcome === 'stuck' ? 'progress'
    : r.outcome === 'value' ? 'safe' : 'unknown';
  return { verdict, type: T, run: r, types, brokenAt, ...(storeError ? { storeError } : {}) };
}

/** The type of the location l_n, as recorded on the location itself (Σ(l)). */
function findCellType(t: Term, n: number): Type | null {
  if (t.tag === 'Loc' && t.n === n && t.ann) return t.ann;
  for (const c of children(t)) { const T = findCellType(c, n); if (T) return T; }
  return null;
}
const findCellTypeIn = (store: readonly Term[], n: number): Type | null => {
  for (const v of store) { const T = findCellType(v, n); if (T) return T; }
  return null;
};

export const auditTerm = (t: Term, bugs: Bugs = NO_BUGS, limits = AUDIT_LIMITS) =>
  audit({ defs: [], main: { term: t, line: 1 } }, bugs, limits);

export const isCounterexample = (a: Audit) => a.verdict === 'preservation' || a.verdict === 'progress';

// ---------- random programs ----------

export type Rng = () => number;

/** A small deterministic pseudo-random generator. */
export function rng(seed: number): Rng {
  let s = seed >>> 0 || 1;
  return () => {
    s ^= s << 13; s >>>= 0;
    s ^= s >>> 17;
    s ^= s << 5; s >>>= 0;
    return s / 0x100000000;
  };
}

const pick = <T>(r: Rng, xs: readonly T[]): T => xs[Math.floor(r() * xs.length)];

const BASE: Type[] = [Nat, Bool, Unit];
function randomType(r: Rng, depth = 1): Type {
  if (depth <= 0 || r() < 0.6) return pick(r, BASE);
  const a = randomType(r, depth - 1), b = randomType(r, depth - 1);
  return pick(r, [arrow(a, b), prod(a, b), sum(a, b)]);
}

/**
 * A random term that *aims* at type T in context ctx. With probability `slip`, a
 * subterm aims at a random type instead: the result is then usually ill typed with
 * the real rules, but may be accepted by a buggy checker, which is what we want.
 */
function gen(r: Rng, T: Type, ctx: Ctx, depth: number, slip: number): Term {
  const S = (U: Type) => (r() < slip ? randomType(r) : U);
  const sub = (U: Type, c: Ctx = ctx) => gen(r, U, c, depth - 1, slip);
  const name = () => `x${ctx.length}`;
  const vars = ctx.filter(([, U]) => typeEq(U, T));
  if (vars.length && r() < 0.3) return v(pick(r, vars)[0]);
  if (depth <= 0 || r() < 0.3) return intro(r, T, ctx, depth, slip);
  const A = randomType(r);
  switch (Math.floor(r() * 7)) {
    case 0: return { tag: 'If', cond: sub(S(Bool)), then: sub(T), else: sub(S(T)) };
    case 1: { const x = name(); return { tag: 'App', fn: { tag: 'Lam', param: x, ann: A, body: sub(T, [...ctx, [x, A]]) }, arg: sub(S(A)) }; }
    case 2: return r() < 0.5 ? { tag: 'Fst', arg: sub(prod(T, A)) } : { tag: 'Snd', arg: sub(prod(A, T)) };
    case 3: {
      const B = randomType(r), x = name(), y = `y${ctx.length}`;
      return { tag: 'Case', scrut: sub(sum(A, B)), lx: x, left: sub(T, [...ctx, [x, A]]), rx: y, right: sub(T, [...ctx, [y, S(B)]]) };
    }
    case 4: { const x = name(); return { tag: 'Let', name: x, value: sub(A), body: sub(T, [...ctx, [x, A]]) }; }
    case 5: { const x = name(), U = S(T); return { tag: 'Fix', arg: { tag: 'Lam', param: x, ann: U, body: sub(T, [...ctx, [x, U]]) } }; }
    default: return intro(r, T, ctx, depth, slip);
  }
}

/** A random term of type T built with T's own constructors. */
function intro(r: Rng, T: Type, ctx: Ctx, depth: number, slip: number): Term {
  const S = (U: Type) => (r() < slip ? randomType(r) : U);
  const sub = (U: Type, c: Ctx = ctx) => gen(r, U, c, depth - 1, slip);
  const small = depth <= 0;
  switch (T.tag) {
    case 'Nat':
      if (small) return pick(r, [{ tag: 'Zero' }, { tag: 'Succ', arg: { tag: 'Zero' } }] as Term[]);
      return pick(r, [() => ({ tag: 'Zero' }), () => ({ tag: 'Succ', arg: sub(S(Nat)) }), () => ({ tag: 'Pred', arg: sub(S(Nat)) })] as (() => Term)[])();
    case 'Bool':
      if (small || r() < 0.5) return { tag: r() < 0.5 ? 'True' : 'False' };
      return { tag: 'IsZero', arg: sub(S(Nat)) };
    case 'Unit': return { tag: 'Unit' };
    case 'Arrow': { const x = `x${ctx.length}`; return { tag: 'Lam', param: x, ann: T.from, body: gen(r, T.to, [...ctx, [x, T.from]], depth - 1, slip) }; }
    case 'Prod': return { tag: 'Pair', fst: sub(T.left), snd: sub(T.right) };
    case 'Sum': return r() < 0.5 ? { tag: 'Inl', arg: sub(S(T.left)), ann: T } : { tag: 'Inr', arg: sub(S(T.right)), ann: T };
    case 'Record': return { tag: 'Record', fields: T.fields.map((f) => ({ label: f.label, term: sub(f.type) })) };
    default: return { tag: 'Unit' }; // type variables and Empty are not generated
  }
}

/** A random closed program of type Nat or Bool (aimed at; not guaranteed). */
export function randomProgram(r: Rng, opts: { depth?: number; slip?: number } = {}): Term {
  return gen(r, r() < 0.6 ? Nat : Bool, [], opts.depth ?? 4, opts.slip ?? 0.15);
}

const SEARCH_LIMITS = { maxSteps: 200, maxSize: 600, maxWork: 20_000 };

export interface SearchResult {
  /** The smallest counterexample found (already shrunk), if any. */
  found: Term | null;
  /** How many programs were generated, and how many of them the checker accepted. */
  tried: number;
  wellTyped: number;
}

/** Generate `tries` random programs, and return the smallest counterexample among them. */
export function search(bugs: Bugs, opts: { seed?: number; tries?: number; slip?: number } = {}): SearchResult {
  const r = rng(opts.seed ?? 1);
  const tries = opts.tries ?? 1000;
  let best: Term | null = null, wellTyped = 0;
  for (let i = 0; i < tries; i++) {
    const t = randomProgram(r, { slip: opts.slip });
    if (!typeOf(t, [], new Map(), bugs)) continue;
    wellTyped++;
    if (best && size(t) >= size(best)) continue;
    if (isCounterexample(auditTerm(t, bugs, SEARCH_LIMITS))) best = t;
  }
  return { found: best && shrink(best, (u) => isCounterexample(auditTerm(u, bugs, SEARCH_LIMITS))), tried: tries, wellTyped };
}

/** All paths in `t`, outermost first. */
function paths(t: Term, p: number[] = [], out: number[][] = []): number[][] {
  out.push(p);
  children(t).forEach((c, i) => paths(c, [...p, i], out));
  return out;
}

const SIMPLE: Term[] = [{ tag: 'Zero' }, { tag: 'True' }, { tag: 'False' }, { tag: 'Unit' }];

/**
 * Make a term smaller while `keep` still holds: repeatedly replace a subterm by one
 * of its own subterms or by a constant (the idea of QuickCheck's shrinking).
 */
export function shrink(t: Term, keep: (t: Term) => boolean, budget = 2000): Term {
  let cur = t;
  for (let changed = true; changed && budget > 0;) {
    changed = false;
    for (const p of paths(cur)) {
      const s = subtermAt(cur, p);
      if (size(s) === 1) continue;
      const kids = children(s);
      for (const c of [...kids, ...kids.flatMap(children), ...SIMPLE]) {
        if (--budget <= 0) break;
        const u = replaceAt(cur, p, c);
        if (keep(u)) { cur = u; changed = true; break; }
      }
      if (changed) break;
    }
  }
  return cur;
}
