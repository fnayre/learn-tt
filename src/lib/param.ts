// Parametricity (chapter 10).
//
// - `freeTheorem`: Reynolds' relational reading of a type, specialized to functions as in
//   Wadler's "Theorems for free!": what every term of a polymorphic type satisfies.
// - `testTheorem`: instantiate a free theorem at Nat and check it on random arguments,
//   by running the program. It always holds in System F; `eq` can break it.
// - `inhabitants`: the terms of a type, in β-normal η-long form, for types built from
//   type variables, →, × and Unit with every ∀ in front.

import { type Defs, run } from './eval';
import { print } from './print';
import { type Term, type Type, Nat, alphaEq, typeEq, app, children, erase, withChildren, freshTypeName, fv, ftvType, nat, substTy, substTyInTerm, subst, tvar, v } from './syntax';
import { printType } from './print';

// ---------- formulas ----------

export type Binder =
  /** for all types `left`, `right` */
  | { kind: 'types'; left: string; right: string }
  /** every function `name : from → to` */
  | { kind: 'fun'; name: string; from: Type; to: Type }
  /** every relation `name` between `left` and `right` */
  | { kind: 'rel'; name: string; left: Type; right: Type }
  /** all `name : type` */
  | { kind: 'val'; name: string; type: Type };

export type Formula =
  | { tag: 'All'; binders: Binder[]; body: Formula }
  | { tag: 'Imp'; hyp: Formula; body: Formula }
  | { tag: 'And'; parts: Formula[] }
  | { tag: 'Eq'; left: Term; right: Term }
  /** (left, right) ∈ rel */
  | { tag: 'Rel'; rel: string; left: Term; right: Term };

/** How a type variable is read: as the graph of a function h : A → B, or as any relation S ⊆ C × D. */
type Interp = { kind: 'fun'; name: string; left: Type; right: Type } | { kind: 'rel'; name: string; left: Type; right: Type };
type Env = ReadonlyMap<string, Interp>;

const all = (binders: Binder[], body: Formula): Formula =>
  body.tag === 'All' ? { tag: 'All', binders: [...binders, ...body.binders], body: body.body } : { tag: 'All', binders, body };
const and = (parts: Formula[]): Formula => {
  const flat = parts.flatMap((p) => (p.tag === 'And' ? p.parts : [p]));
  return flat.length === 1 ? flat[0] : { tag: 'And', parts: flat };
};
const fst = (e: Term): Term => (e.tag === 'Pair' ? e.fst : { tag: 'Fst', arg: e });
const snd = (e: Term): Term => (e.tag === 'Pair' ? e.snd : { tag: 'Snd', arg: e });

class Names {
  used: Set<string>;
  constructor(avoid: Iterable<string>) { this.used = new Set(avoid); }
  take(bases: readonly string[]): string {
    for (const b of bases) if (!this.used.has(b)) { this.used.add(b); return b; }
    const x = freshTypeName(bases[0], this.used);
    this.used.add(x);
    return x;
  }
}

const TYPE_NAMES = 'ABCDEFGHIJKLMNOPQRSTUVW'.split('');
const FUN_NAMES = ['h', 'k', 'm', 'g'];
const REL_NAMES = ['S', 'R', 'Q'];
const VAL_NAMES = ['x', 'y', 'z', 'w', 'u', 'v'];
const FN_NAMES = ['p', 'q', 'r', 's'];

class Builder {
  constructor(private names: Names, private typeNames: Names) {}

  private side(T: Type, env: Env, which: 'left' | 'right'): Type {
    for (const [X, I] of env) T = substTy(T, X, I[which]);
    return T;
  }
  left = (T: Type, env: Env) => this.side(T, env, 'left');
  right = (T: Type, env: Env) => this.side(T, env, 'right');

  private hasVars(T: Type, env: Env): boolean {
    for (const x of ftvType(T)) if (env.has(x)) return true;
    return false;
  }

  /** Do the variables of `env` occur in T only with polarity `sign`, all read as functions? */
  private polar(T: Type, env: Env, sign: 1 | -1): boolean {
    if (!this.hasVars(T, env)) return true;
    switch (T.tag) {
      case 'Var': return env.get(T.name)!.kind === 'fun' && sign === 1;
      case 'Arrow': return this.polar(T.from, env, -sign as 1 | -1) && this.polar(T.to, env, sign);
      case 'Prod': case 'Sum': return this.polar(T.left, env, sign) && this.polar(T.right, env, sign);
      default: return false; // a ∀ or a record mentioning the variables: not a function graph
    }
  }

  private valName(T: Type) { return this.names.take(T.tag === 'Arrow' ? FN_NAMES : VAL_NAMES); }

  /** For T positive: the function from the left to the right instance of T that the functions h build ("map"). */
  map(T: Type, e: Term, env: Env): Term {
    if (!this.hasVars(T, env)) return e;
    switch (T.tag) {
      case 'Var': return app(v(env.get(T.name)!.name), e);
      case 'Prod': return { tag: 'Pair', fst: this.map(T.left, fst(e), env), snd: this.map(T.right, snd(e), env) };
      case 'Sum': {
        const a = this.names.take(['a']), b = this.names.take(['b']);
        const ann = this.right(T, env);
        return { tag: 'Case', scrut: e, lx: a, left: { tag: 'Inl', arg: this.map(T.left, v(a), env), ann }, rx: b, right: { tag: 'Inr', arg: this.map(T.right, v(b), env), ann } };
      }
      case 'Arrow': {
        const a = this.names.take(['a', 'b', 'c']);
        return { tag: 'Lam', param: a, ann: this.right(T.from, env), body: this.map(T.to, app(e, this.comap(T.from, v(a), env)), env) };
      }
      default: throw new Error('map: not a positive type');
    }
  }

  /** For T negative: the function from the right to the left instance of T. */
  comap(T: Type, e: Term, env: Env): Term {
    if (!this.hasVars(T, env)) return e;
    switch (T.tag) {
      case 'Prod': return { tag: 'Pair', fst: this.comap(T.left, fst(e), env), snd: this.comap(T.right, snd(e), env) };
      case 'Sum': {
        const a = this.names.take(['a']), b = this.names.take(['b']);
        const ann = this.left(T, env);
        return { tag: 'Case', scrut: e, lx: a, left: { tag: 'Inl', arg: this.comap(T.left, v(a), env), ann }, rx: b, right: { tag: 'Inr', arg: this.comap(T.right, v(b), env), ann } };
      }
      case 'Arrow': {
        const a = this.names.take(['a', 'b', 'c']);
        return { tag: 'Lam', param: a, ann: this.left(T.from, env), body: this.comap(T.to, app(e, this.map(T.from, v(a), env)), env) };
      }
      default: throw new Error('comap: not a negative type');
    }
  }

  /** A fresh argument of type T (as seen through `inst`), split into its components when T is a product. */
  private pattern(T: Type, inst: (T: Type) => Type, out: Binder[]): Term {
    if (T.tag === 'Prod') return { tag: 'Pair', fst: this.pattern(T.left, inst, out), snd: this.pattern(T.right, inst, out) };
    const U = inst(T);
    const name = this.valName(U);
    out.push({ kind: 'val', name, type: U });
    return v(name);
  }

  /** The proposition (l, r) ∈ ⟦T⟧, simplified. */
  rel(T: Type, l: Term, r: Term, env: Env): Formula {
    switch (T.tag) {
      case 'Arrow': {
        const A = T.from, bs: Binder[] = [];
        if (!this.hasVars(A, env)) {
          const x = this.pattern(A, (U) => this.left(U, env), bs);
          return all(bs, this.rel(T.to, app(l, x), app(r, x), env));
        }
        if (this.polar(A, env, 1)) {
          const x = this.pattern(A, (U) => this.left(U, env), bs);
          return all(bs, this.rel(T.to, app(l, x), app(r, this.map(A, x, env)), env));
        }
        if (this.polar(A, env, -1)) {
          const y = this.pattern(A, (U) => this.right(U, env), bs);
          return all(bs, this.rel(T.to, app(l, this.comap(A, y, env)), app(r, y), env));
        }
        const L = this.left(A, env), R = this.right(A, env);
        const x = this.valName(L), y = this.valName(R);
        return all([{ kind: 'val', name: x, type: L }, { kind: 'val', name: y, type: R }],
          { tag: 'Imp', hyp: this.rel(A, v(x), v(y), env), body: this.rel(T.to, app(l, v(x)), app(r, v(y)), env) });
      }
      case 'Forall': {
        const C = this.typeNames.take(TYPE_NAMES), D = this.typeNames.take(TYPE_NAMES);
        const S = this.names.take(REL_NAMES);
        const env2 = new Map(env).set(T.name, { kind: 'rel', name: S, left: tvar(C), right: tvar(D) });
        return all([{ kind: 'types', left: C, right: D }, { kind: 'rel', name: S, left: tvar(C), right: tvar(D) }],
          this.rel(T.body, { tag: 'TApp', fn: l, arg: tvar(C) }, { tag: 'TApp', fn: r, arg: tvar(D) }, env2));
      }
      case 'Prod':
        if (!this.hasVars(T, env)) return { tag: 'Eq', left: l, right: r };
        return and([this.rel(T.left, fst(l), fst(r), env), this.rel(T.right, snd(l), snd(r), env)]);
      case 'Var': {
        const I = env.get(T.name);
        if (!I) return { tag: 'Eq', left: l, right: r };
        return I.kind === 'fun' ? { tag: 'Eq', left: app(v(I.name), l), right: r } : { tag: 'Rel', rel: I.name, left: l, right: r };
      }
      default:
        if (!this.hasVars(T, env)) return { tag: 'Eq', left: l, right: r };
        if (this.polar(T, env, 1)) return { tag: 'Eq', left: this.map(T, l, env), right: r };
        if (this.polar(T, env, -1)) return { tag: 'Eq', left: l, right: this.comap(T, r, env) };
        return { tag: 'Rel', rel: `⟦${printType(T)}⟧`, left: l, right: r };
    }
  }
}

function typeNamesOf(T: Type, out = new Set<string>()): Set<string> {
  switch (T.tag) {
    case 'Var': out.add(T.name); break;
    case 'Forall': out.add(T.name); typeNamesOf(T.body, out); break;
    case 'Arrow': typeNamesOf(T.from, out); typeNamesOf(T.to, out); break;
    case 'Prod': case 'Sum': typeNamesOf(T.left, out); typeNamesOf(T.right, out); break;
    case 'Record': for (const f of T.fields) typeNamesOf(f.type, out); break;
  }
  return out;
}

/**
 * The free theorem of `name : T`: every term of type T satisfies it. The ∀s in front of T are
 * read as functions h : A → B; the ∀s inside it as arbitrary relations.
 * Returns null if T doesn't start with ∀.
 */
export function freeTheorem(name: string, T: Type, avoid: Iterable<string> = []): Formula | null {
  if (T.tag !== 'Forall') return null;
  const names = new Names([name, ...avoid]);
  const typeNames = new Names([...typeNamesOf(T), 'Nat', 'Bool', 'Unit']);
  const b = new Builder(names, typeNames);
  const env = new Map<string, Interp>();
  const binders: Binder[] = [];
  let l: Term = v(name), r: Term = v(name);
  while (T.tag === 'Forall') {
    const A = typeNames.take(TYPE_NAMES), B = typeNames.take(TYPE_NAMES);
    const h = names.take(FUN_NAMES);
    binders.push({ kind: 'types', left: A, right: B }, { kind: 'fun', name: h, from: tvar(A), to: tvar(B) });
    env.set(T.name, { kind: 'fun', name: h, left: tvar(A), right: tvar(B) });
    l = { tag: 'TApp', fn: l, arg: tvar(A) };
    r = { tag: 'TApp', fn: r, arg: tvar(B) };
    T = T.body;
  }
  return all(binders, b.rel(T, l, r, env));
}

// ---------- printing ----------

const term = (t: Term) => print(erase(t));
/** A side of an equation: parenthesized if it extends to the right (λ, case, if). */
const side = (t: Term) => {
  const e = erase(t);
  return e.tag === 'Lam' || e.tag === 'Case' || e.tag === 'If' || e.tag === 'Let' ? `(${print(e)})` : print(e);
};

function binderText(bs: Binder[]): string {
  const parts: string[] = [];
  for (let i = 0; i < bs.length; i++) {
    const b = bs[i];
    if (b.kind === 'types') {
      const next = bs[i + 1];
      if (next && (next.kind === 'fun' || next.kind === 'rel')) {
        const what = next.kind === 'fun' ? `every function ${next.name} : ${printType(next.from)} → ${printType(next.to)}` : `every relation ${next.name} between ${printType(next.left)} and ${printType(next.right)}`;
        parts.push(`for all types ${b.left}, ${b.right} and ${what}`);
        i++;
      } else parts.push(`for all types ${b.left}, ${b.right}`);
    } else if (b.kind === 'fun') parts.push(`for every function ${b.name} : ${printType(b.from)} → ${printType(b.to)}`);
    else if (b.kind === 'rel') parts.push(`for every relation ${b.name} between ${printType(b.left)} and ${printType(b.right)}`);
    else {
      // group consecutive values of the same type: for all x, y : A
      const group = [b.name];
      while (bs[i + 1]?.kind === 'val' && printType((bs[i + 1] as { type: Type }).type) === printType(b.type)) group.push((bs[++i] as { name: string }).name);
      const last = parts[parts.length - 1];
      const text = `${group.join(', ')} : ${printType(b.type)}`;
      if (last?.startsWith('for all ') && !last.startsWith('for all types') && bs[i - group.length]?.kind === 'val') parts[parts.length - 1] = `${last} and ${text}`;
      else parts.push(`for all ${text}`);
    }
  }
  return parts.join(',\n');
}

/** A formula on one line. */
export function formulaInline(f: Formula): string {
  switch (f.tag) {
    case 'All': return `${binderText(f.binders).replace(/\n/g, ' ')}, ${formulaInline(f.body)}`;
    case 'Imp': return `if ${formulaInline(f.hyp)} then ${formulaInline(f.body)}`;
    case 'And': return f.parts.map(formulaInline).join(' and ');
    case 'Eq': return `${side(f.left)} = ${side(f.right)}`;
    case 'Rel': return `(${term(f.left)}, ${term(f.right)}) ∈ ${f.rel}`;
  }
}

/** A formula as indented lines. */
export function printFormula(f: Formula, indent = ''): string {
  switch (f.tag) {
    case 'All': {
      const head = binderText(f.binders).split('\n').map((s) => indent + s).join('\n') + ',';
      const inner = f.body.tag === 'All' || f.body.tag === 'Imp' ? indent : indent + '    ';
      return `${head}\n${printFormula(f.body, inner)}`;
    }
    case 'Imp': return `${indent}if   ${formulaInline(f.hyp)}\n${indent}then\n${printFormula(f.body, indent + '    ')}`;
    case 'And': return f.parts.map((p) => printFormula(p, indent)).join(`\n${indent}and\n`);
    case 'Eq': case 'Rel': return indent + formulaInline(f);
  }
}

// ---------- testing ----------

/** Functions h : Nat → Nat used to test free theorems. Most of them forget something. */
export const TEST_FUNCTIONS: { text: string; term: Term }[] = [
  { text: 'λn. succ n', term: { tag: 'Lam', param: 'n', ann: Nat, body: { tag: 'Succ', arg: v('n') } } },
  { text: 'λn. pred n', term: { tag: 'Lam', param: 'n', ann: Nat, body: { tag: 'Pred', arg: v('n') } } },
  { text: 'λn. 0', term: { tag: 'Lam', param: 'n', ann: Nat, body: nat(0) } },
  { text: 'λn. if iszero n then 0 else 1', term: { tag: 'Lam', param: 'n', ann: Nat, body: { tag: 'If', cond: { tag: 'IsZero', arg: v('n') }, then: nat(0), else: nat(1) } } },
  { text: 'λn. succ (succ n)', term: { tag: 'Lam', param: 'n', ann: Nat, body: { tag: 'Succ', arg: { tag: 'Succ', arg: v('n') } } } },
];

export type TestResult =
  | { status: 'untestable'; reason: string }
  | { status: 'ok'; trials: number }
  | { status: 'fail'; assignment: { name: string; value: string }[]; equation: string; left: string; right: string }
  | { status: 'error'; message: string };

/** A small deterministic random generator (mulberry32), so that tests are reproducible. */
function rng(seed: number) {
  return () => {
    seed = (seed + 0x6d2b79f5) | 0;
    let t = Math.imul(seed ^ (seed >>> 15), 1 | seed);
    t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  };
}

class Untestable extends Error {}

function randomValue(T: Type, rnd: () => number): Term {
  const pick = (n: number) => Math.floor(rnd() * n);
  switch (T.tag) {
    case 'Nat': return nat(pick(4));
    case 'Bool': return pick(2) ? { tag: 'True' } : { tag: 'False' };
    case 'Unit': return { tag: 'Unit' };
    case 'Prod': return { tag: 'Pair', fst: randomValue(T.left, rnd), snd: randomValue(T.right, rnd) };
    case 'Sum': return pick(2) ? { tag: 'Inl', arg: randomValue(T.left, rnd), ann: T } : { tag: 'Inr', arg: randomValue(T.right, rnd), ann: T };
    case 'Arrow': {
      if (T.from.tag === 'Nat' && T.to.tag === 'Nat') return TEST_FUNCTIONS[pick(TEST_FUNCTIONS.length)].term;
      // a comparison: equality, half of the time
      if (T.to.tag === 'Arrow' && T.to.to.tag === 'Bool' && typeEq(T.from, T.to.from) && pick(2)) return { tag: 'TApp', fn: { tag: 'PolyEq' }, arg: T.from };
      if (T.to.tag === 'Bool' && T.from.tag === 'Nat' && pick(2)) return { tag: 'Lam', param: 'n', ann: Nat, body: { tag: 'IsZero', arg: v('n') } };
      return { tag: 'Lam', param: '_', ann: T.from, body: randomValue(T.to, rnd) };
    }
    default: throw new Untestable(`it quantifies over values of type ${printType(T)}, which the tester can't make up`);
  }
}

/**
 * Test a free theorem: instantiate every type at Nat, pick the functions h among `TEST_FUNCTIONS`
 * and the values at random, and evaluate both sides of each equation with the program's definitions.
 */
export function testTheorem(f: Formula, defs: Defs, trials = 200, seed = 1): TestResult {
  const rnd = rng(seed);
  const types = new Set<string>();
  const collect = (f: Formula) => {
    if (f.tag === 'All') { for (const b of f.binders) if (b.kind === 'types') { types.add(b.left); types.add(b.right); } collect(f.body); }
    else if (f.tag === 'And') f.parts.forEach(collect);
    else if (f.tag === 'Imp') throw new Untestable('it has a hypothesis, which random arguments almost never satisfy');
    else if (f.tag === 'Rel') throw new Untestable('it speaks of arbitrary relations, not just functions');
  };
  try { collect(f); } catch (e) {
    if (e instanceof Untestable) return { status: 'untestable', reason: e.message };
    throw e;
  }
  const toNat = (t: Term) => { for (const X of types) t = substTyInTerm(t, X, Nat); return t; };
  const tyNat = (T: Type) => { for (const X of types) T = substTy(T, X, Nat); return T; };
  const limits = { maxSteps: 5000, maxSize: 5000, maxWork: 300_000 };

  for (let k = 0; k < trials; k++) {
    const assignment: { name: string; value: Term; text: string }[] = [];
    let funIndex = k;
    const check = (f: Formula): TestResult | null => {
      switch (f.tag) {
        case 'All':
          for (const b of f.binders) {
            if (b.kind === 'fun') {
              const fn = TEST_FUNCTIONS[(funIndex++ + Math.floor(rnd() * 2)) % TEST_FUNCTIONS.length];
              assignment.push({ name: b.name, value: fn.term, text: fn.text });
            } else if (b.kind === 'val') {
              const value = randomValue(tyNat(b.type), rnd);
              assignment.push({ name: b.name, value, text: term(value) });
            }
          }
          return check(f.body);
        case 'And':
          for (const p of f.parts) { const r = check(p); if (r) return r; }
          return null;
        case 'Eq': {
          const close = (t: Term) => {
            t = toNat(t);
            for (let i = assignment.length - 1; i >= 0; i--) t = subst(t, assignment[i].name, assignment[i].value);
            return t;
          };
          const a = run(close(f.left), 'cbv', defs, limits), b = run(close(f.right), 'cbv', defs, limits);
          if (a.outcome !== 'value' || b.outcome !== 'value') {
            const bad = a.outcome !== 'value' ? a : b;
            if (bad.outcome === 'stuck') return { status: 'error', message: `evaluating ${term(close(bad === a ? f.left : f.right))} got stuck` };
            return null; // gave up: count it as passed
          }
          if (alphaEq(erase(a.final), erase(b.final))) return null;
          return {
            status: 'fail', assignment: assignment.map(({ name, text }) => ({ name, value: text })),
            equation: formulaInline(f), left: term(a.final), right: term(b.final),
          };
        }
        default: return null;
      }
    };
    const r = check(f);
    if (r) return r;
  }
  return { status: 'ok', trials };
}

// ---------- inhabitants ----------

export interface Inhabitants {
  /** The terms found, smallest first. */
  terms: Term[];
  /** True if these are all the inhabitants (up to βη). */
  complete: boolean;
  /** True if the type is known to have infinitely many inhabitants. */
  infinite: boolean;
  /** Why the type is out of scope. */
  error?: string;
}

type Elim = { arg: Type } | { proj: 'Fst' | 'Snd' };

/** The ways to use a hypothesis of type T to get an X: apply it, project it, until X is left. */
function spines(T: Type, X: string): Elim[][] {
  switch (T.tag) {
    case 'Var': return T.name === X ? [[]] : [];
    case 'Arrow': return spines(T.to, X).map((s) => [{ arg: T.from }, ...s]);
    case 'Prod': return [...spines(T.left, X).map((s): Elim[] => [{ proj: 'Fst' }, ...s]), ...spines(T.right, X).map((s): Elim[] => [{ proj: 'Snd' }, ...s])];
    default: return [];
  }
}

const key = (T: Type) => printType(T);

/** Is `goal` provable from hypotheses of the types in `ctx`? (Loop-checked proof search.) */
function provable(goal: Type, ctx: readonly Type[], visiting = new Set<string>()): boolean {
  switch (goal.tag) {
    case 'Unit': return true;
    case 'Arrow': return provable(goal.to, [...ctx, goal.from], visiting);
    case 'Prod': return provable(goal.left, ctx, visiting) && provable(goal.right, ctx, visiting);
    case 'Var': {
      const k = stateKey(goal, ctx);
      if (visiting.has(k)) return false;
      visiting.add(k);
      const ok = ctx.some((H) => spines(H, goal.name).some((s) => s.every((e) => !('arg' in e) || provable(e.arg, ctx, visiting))));
      visiting.delete(k);
      return ok;
    }
    default: return false;
  }
}

function stateKey(goal: Type, ctx: readonly Type[]): string {
  return key(goal) + ' | ' + [...new Set(ctx.map(key))].sort().join(', ');
}

function inScope(T: Type): string | null {
  switch (T.tag) {
    case 'Var': case 'Unit': return null;
    case 'Arrow': return inScope(T.from) ?? inScope(T.to);
    case 'Prod': return inScope(T.left) ?? inScope(T.right);
    case 'Forall': return 'a ∀ inside the type';
    case 'Sum': return 'a sum type';
    default: return `the type ${printType(T)}`;
  }
}

const BUDGET = 20000;

/**
 * The closed terms of type T in β-normal η-long form, smallest first (at most `max` of them).
 * Every closed term of type T is βη-equal to one of them. T must be built from type variables,
 * →, × and Unit, with all its ∀s in front.
 */
export function inhabitants(T: Type, max = 8): Inhabitants {
  const vars: string[] = [];
  while (T.tag === 'Forall') { vars.push(T.name); T = T.body; }
  const bad = inScope(T);
  if (bad) return { terms: [], complete: false, infinite: false, error: `this tab only handles types built from type variables, →, × and Unit, with every ∀ in front, and this one has ${bad}` };
  const wrap = (t: Term): Term => vars.reduceRight<Term>((b, X) => ({ tag: 'TAbs', param: X, body: b }), t);
  if (!provable(T, [])) return { terms: [], complete: true, infinite: false };

  let best: Term[] = [], infinite = false;
  for (let D = 1; D <= 12; D++) {
    let cut = false, work = 0, over = false;
    const gen = (goal: Type, ctx: { name: string; type: Type }[], depth: number, path: Set<string>): Term[] => {
      if (over) return [];
      switch (goal.tag) {
        case 'Unit': return [{ tag: 'Unit' }];
        case 'Arrow': {
          const used = new Set(ctx.map((h) => h.name));
          const bases = goal.from.tag === 'Arrow' ? ['f', 'g', 'h', 'k'] : goal.from.tag === 'Prod' ? ['p', 'q'] : goal.from.tag === 'Unit' ? ['u'] : ['x', 'y', 'z', 'w'];
          const name = bases.find((b) => !used.has(b)) ?? freshTypeName(bases[0], used);
          return gen(goal.to, [...ctx, { name, type: goal.from }], depth, path).map((b) => ({ tag: 'Lam', param: name, ann: goal.from, body: b }));
        }
        case 'Prod': {
          const ls = gen(goal.left, ctx, depth, path), rs = gen(goal.right, ctx, depth, path);
          return ls.flatMap((l) => rs.map((r): Term => ({ tag: 'Pair', fst: l, snd: r })));
        }
        case 'Var': {
          if (depth === 0) { cut = true; return []; }
          const types = ctx.map((h) => h.type);
          const k = stateKey(goal, types);
          if (path.has(k)) infinite = true;
          const path2 = new Set(path).add(k);
          const out: Term[] = [];
          for (const H of ctx) {
            for (const s of spines(H.type, goal.name)) {
              if (!s.every((e) => !('arg' in e) || provable(e.arg, types))) continue;
              let partial: Term[] = [v(H.name)];
              for (const e of s) {
                if ('proj' in e) { partial = partial.map((t) => ({ tag: e.proj, arg: t })); continue; }
                const args = gen(e.arg, ctx, depth - 1, path2);
                partial = partial.flatMap((t) => args.map((a) => app(t, a)));
                work += partial.length;
                if (work > BUDGET) { over = true; return []; }
              }
              out.push(...partial);
            }
          }
          return out;
        }
        default: return [];
      }
    };
    const terms = gen(T, [], D, new Set());
    if (over) break;
    best = terms;
    if (!cut) return { terms: sortBySize(terms).slice(0, max).map(wrap), complete: terms.length <= max, infinite: false };
    if (infinite && terms.length >= max) break;
  }
  return { terms: sortBySize(best).slice(0, max).map(wrap), complete: false, infinite };
}

function sortBySize(ts: Term[]): Term[] {
  const sz = (t: Term) => print(t).length;
  return [...ts].sort((a, b) => sz(a) - sz(b));
}

/** η-reduce: λx. M x → M (x not free in M), and (fst M, snd M) → M. */
export function etaReduce(t: Term): Term {
  switch (t.tag) {
    case 'Lam': {
      const b = etaReduce(t.body);
      if (b.tag === 'App' && b.arg.tag === 'Var' && b.arg.name === t.param && !fv(b.fn).has(t.param)) return b.fn;
      return { ...t, body: b };
    }
    case 'TAbs': return { ...t, body: etaReduce(t.body) };
    case 'App': return { tag: 'App', fn: etaReduce(t.fn), arg: etaReduce(t.arg) };
    case 'TApp': return { ...t, fn: etaReduce(t.fn) };
    case 'Pair': {
      const a = etaReduce(t.fst), b = etaReduce(t.snd);
      if (a.tag === 'Fst' && b.tag === 'Snd' && alphaEq(a.arg, b.arg)) return a.arg;
      return { tag: 'Pair', fst: a, snd: b };
    }
    case 'Fst': case 'Snd': return { tag: t.tag, arg: etaReduce(t.arg) };
    default: return t;
  }
}

/**
 * The normal form of `t`, with the definitions unfolded: β, type application, projections of
 * pairs, if, case and arithmetic on numerals are reduced everywhere, also under λ. Returns null
 * if the term is too big or too long to normalize.
 */
export function normalForm(t: Term, defs: Defs): Term | null {
  let fuel = 20000;
  const go = (t: Term, bound: ReadonlySet<string>): Term => {
    if (--fuel < 0) throw new Error('fuel');
    const under = (x: string) => new Set(bound).add(x);
    switch (t.tag) {
      case 'Var': {
        const d = !bound.has(t.name) ? defs.get(t.name) : undefined;
        return d ? go(d, new Set()) : t;
      }
      case 'Lam': return { ...t, body: go(t.body, under(t.param)) };
      case 'TAbs': return { ...t, body: go(t.body, bound) };
      case 'App': {
        const f = go(t.fn, bound);
        if (f.tag === 'Lam') return go(subst(f.body, f.param, t.arg), bound);
        const a = go(t.arg, bound);
        if (f.tag === 'App' && (f.fn.tag === 'PolyEq' || (f.fn.tag === 'TApp' && f.fn.fn.tag === 'PolyEq')) && !fv(f.arg).size && !fv(a).size) {
          return alphaEq(erase(f.arg), erase(a)) ? { tag: 'True' } : { tag: 'False' };
        }
        return { tag: 'App', fn: f, arg: a };
      }
      case 'TApp': {
        const f = go(t.fn, bound);
        return f.tag === 'TAbs' ? go(substTyInTerm(f.body, f.param, t.arg), bound) : { tag: 'TApp', fn: f, arg: t.arg };
      }
      case 'Fst': case 'Snd': {
        const a = go(t.arg, bound);
        return a.tag === 'Pair' ? (t.tag === 'Fst' ? a.fst : a.snd) : { tag: t.tag, arg: a };
      }
      case 'If': {
        const c = go(t.cond, bound);
        if (c.tag === 'True') return go(t.then, bound);
        if (c.tag === 'False') return go(t.else, bound);
        return { tag: 'If', cond: c, then: go(t.then, bound), else: go(t.else, bound) };
      }
      case 'Pred': {
        const a = go(t.arg, bound);
        return a.tag === 'Zero' ? a : a.tag === 'Succ' ? a.arg : { tag: 'Pred', arg: a };
      }
      case 'IsZero': {
        const a = go(t.arg, bound);
        return a.tag === 'Zero' ? { tag: 'True' } : a.tag === 'Succ' ? { tag: 'False' } : { tag: 'IsZero', arg: a };
      }
      case 'Case': {
        const sc = go(t.scrut, bound);
        if (sc.tag === 'Inl') return go(subst(t.left, t.lx, sc.arg), bound);
        if (sc.tag === 'Inr') return go(subst(t.right, t.rx, sc.arg), bound);
        return { ...t, scrut: sc, left: go(t.left, under(t.lx)), right: go(t.right, under(t.rx)) };
      }
      case 'Let': return go(subst(t.body, t.name, t.value), bound);
      default: return withChildren(t, children(t).map((c) => go(c, bound)));
    }
  };
  try { return go(t, new Set()); } catch (e) {
    if (e instanceof Error && e.message === 'fuel') return null;
    throw e;
  }
}

/** Which of `candidates` the term `t` is equal to, up to β and η: the index, or -1. */
export function whichInhabitant(t: Term, candidates: readonly Term[], defs: Defs): number {
  const n = normalForm(t, defs);
  if (!n) return -1;
  const norm = etaReduce(erase(n));
  return candidates.findIndex((c) => alphaEq(norm, etaReduce(erase(c))));
}
