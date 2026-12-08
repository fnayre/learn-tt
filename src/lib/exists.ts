// Existential types (chapter 11).
//
// - `encodeProgram`: the encoding of ∃ with ∀:  ∃X. T  ≡  ∀R. (∀X. T → R) → R.
//   A package becomes a function that hands its witness type and implementation to a
//   client; opening a package applies it to the client. The translation is type-directed:
//   opening a package needs the type of the body, to instantiate R.
// - `observe`: representation independence, tested. Two packages of the same type ∃X. {…}
//   are interchangeable if no client can tell them apart; generate clients at random,
//   run them against each package and compare what they observe.

import { type Defs, type Run, run } from './eval';
import type { Program } from './parser';
import { print } from './print';
import { type Ctx, type Globals, KIND, checkProgram, typeOf } from './typecheck';
import { type Term, type Type, allNames, app, arrow, freshTypeName, fresh, ftvType, nat, substTy, substTyInTerm, tvar, typeEq, v } from './syntax';

// ---------- the encoding ----------

/** Every capitalized name in a type or a term: type variables, bound or free, and abbreviations. */
function capitalNames(x: unknown, out = new Set<string>()): Set<string> {
  for (const m of JSON.stringify(x).match(/"[A-Z][A-Za-z0-9_']*[₀-₉]*"/g) ?? []) out.add(m.slice(1, -1));
  return out;
}

/** The encoding of a type: each ∃X. T becomes ∀R. (∀X. T → R) → R. */
export function encodeType(T: Type, avoid: ReadonlySet<string> = new Set()): Type {
  switch (T.tag) {
    case 'Exists': {
      const body = encodeType(T.body, avoid);
      const R = freshResult(new Set([...avoid, ...ftvType(body), T.name]));
      return { tag: 'Forall', name: R, body: arrow({ tag: 'Forall', name: T.name, body: arrow(body, tvar(R)) }, tvar(R)) };
    }
    case 'Forall': return { tag: 'Forall', name: T.name, body: encodeType(T.body, avoid) };
    case 'Arrow': return arrow(encodeType(T.from, avoid), encodeType(T.to, avoid));
    case 'Prod': case 'Sum': return { tag: T.tag, left: encodeType(T.left, avoid), right: encodeType(T.right, avoid) };
    case 'Record': return { tag: 'Record', fields: T.fields.map((f) => ({ label: f.label, type: encodeType(f.type, avoid) })) };
    default: return T;
  }
}

const freshResult = (avoid: ReadonlySet<string>) => (avoid.has('R') ? freshTypeName('R', avoid) : 'R');

export class EncodeError extends Error {}

/** The encoding of a well-typed term in the context `ctx`; `avoid` holds names that must not be captured. */
export function encodeTerm(t: Term, ctx: Ctx, globals: Globals, avoid: ReadonlySet<string>): Term {
  const typeIn = (t: Term, ctx: Ctx): Type => {
    const T = typeOf(t, ctx, globals, undefined, { closedTypes: true });
    if (!T) throw new EncodeError('the program has a type error');
    return T;
  };
  const ty = (T: Type) => encodeType(T, avoid);
  const go = (t: Term, ctx: Ctx): Term => {
    switch (t.tag) {
      case 'Pack': {
        // {*S, u} as ∃X. U  ↦  ΛR. λk:(∀X. U → R). k [S] u
        if (t.ann.tag !== 'Exists') throw new EncodeError('a package without an existential type');
        const enc = ty(t.ann) as Type & { tag: 'Forall' };
        const R = enc.name, kT = (enc.body as Type & { tag: 'Arrow' }).from;
        const used = new Set([...allNames(t), ...globals.keys()]);
        const k = used.has('k') ? fresh('k', used) : 'k';
        const body: Term = app({ tag: 'TApp', fn: v(k), arg: ty(t.witness) }, go(t.arg, ctx));
        return { tag: 'TAbs', param: R, body: { tag: 'Lam', param: k, ann: kT, body } };
      }
      case 'Unpack': {
        // let {X, x} = p in u  ↦  p [T] (ΛX. λx:U. u), where T is the type of u
        const P = typeIn(t.value, ctx);
        if (P.tag !== 'Exists') throw new EncodeError('opening something that is not a package');
        let { tyName, body } = t;
        const scope = new Set(ctx.filter(([, T]) => T.tag === 'Kind').map(([x]) => x));
        if (scope.has(tyName)) {
          const Y = freshTypeName(tyName, new Set([...scope, ...capitalNames(body)]));
          body = substTyInTerm(body, tyName, tvar(Y));
          tyName = Y;
        }
        const U = substTy(P.body, P.name, tvar(tyName));
        const inner: Ctx = [...ctx, [tyName, KIND], [t.name, U]];
        const T = typeIn(body, inner);
        const client: Term = { tag: 'TAbs', param: tyName, body: { tag: 'Lam', param: t.name, ann: ty(U), body: go(body, inner) } };
        return app({ tag: 'TApp', fn: go(t.value, ctx), arg: ty(T) }, client);
      }
      case 'Lam': return { ...t, ann: t.ann && ty(t.ann), body: go(t.body, [...ctx, [t.param, t.ann!]]) };
      case 'TAbs': return { ...t, body: go(t.body, [...ctx, [t.param, KIND]]) };
      case 'TApp': return { tag: 'TApp', fn: go(t.fn, ctx), arg: ty(t.arg) };
      case 'Inl': case 'Inr': return { ...t, ann: t.ann && ty(t.ann), arg: go(t.arg, ctx) };
      case 'Absurd': case 'Abort': return { ...t, ann: ty(t.ann), arg: go(t.arg, ctx) };
      case 'Let': return { ...t, value: go(t.value, ctx), body: go(t.body, [...ctx, [t.name, typeIn(t.value, ctx)]]) };
      case 'Case': {
        const S = typeIn(t.scrut, ctx);
        if (S.tag !== 'Sum') throw new EncodeError('case of something that is not a sum');
        return { ...t, scrut: go(t.scrut, ctx), left: go(t.left, [...ctx, [t.lx, S.left]]), right: go(t.right, [...ctx, [t.rx, S.right]]) };
      }
      case 'App': return { tag: 'App', fn: go(t.fn, ctx), arg: go(t.arg, ctx) };
      case 'If': return { tag: 'If', cond: go(t.cond, ctx), then: go(t.then, ctx), else: go(t.else, ctx) };
      case 'Pair': return { tag: 'Pair', fst: go(t.fst, ctx), snd: go(t.snd, ctx) };
      case 'Record': return { tag: 'Record', fields: t.fields.map((f) => ({ label: f.label, term: go(f.term, ctx) })) };
      case 'Succ': case 'Pred': case 'IsZero': case 'Fst': case 'Snd': case 'Fix': case 'CallCC': return { tag: t.tag, arg: go(t.arg, ctx) };
      case 'Proj': return { ...t, arg: go(t.arg, ctx) };
      default: return t;
    }
  };
  return go(t, ctx);
}

export interface EncodedItem {
  /** null for the program's final expression */
  name: string | null;
  term: Term;
  /** The type of the original item, and its encoding. */
  type: Type;
  encodedType: Type;
  /** The type checker's verdict on the encoded term. */
  checkedType: Type | null;
}

export interface Encoded {
  items: EncodedItem[];
  /** The type abbreviations, encoded. */
  types: { name: string; type: Type }[];
  /** The encoded program, ready to run. */
  program: Program;
}

/** Encode a well-typed program. Throws `EncodeError` if it has a type error. */
export function encodeProgram(prog: Program): Encoded {
  const avoid = capitalNames(prog);
  const checked = checkProgram(prog, undefined, { closedTypes: true });
  if (checked.some((c) => !c.type)) throw new EncodeError('the program has a type error');
  const globals = new Map<string, Type | null>();
  const items: { name: string | null; term: Term; type: Type; encodedType: Type }[] = [];
  const out: Program = { defs: [], main: null, types: [] };
  for (const [i, d] of prog.defs.entries()) {
    const type = checked[i].type!;
    const term = encodeTerm(d.term, [], globals, avoid);
    globals.set(d.name, type);
    items.push({ name: d.name, term, type, encodedType: encodeType(type, avoid) });
    out.defs.push({ name: d.name, term, line: d.line });
  }
  if (prog.main) {
    const type = checked[checked.length - 1].type!;
    const term = encodeTerm(prog.main.term, [], globals, avoid);
    items.push({ name: null, term, type, encodedType: encodeType(type, avoid) });
    out.main = { term, line: prog.main.line };
  }
  const recheck = checkProgram(out, undefined, { closedTypes: true });
  const types = (prog.types ?? []).map((a) => ({ name: a.name, type: encodeType(a.type, avoid) }));
  out.types = types.map((a, i) => ({ ...a, line: prog.types![i].line }));
  return { items: items.map((it, i) => ({ ...it, checkedType: recheck[i].type })), types, program: out };
}

/** Does a type mention ∃? */
export function hasExists(T: Type): boolean {
  switch (T.tag) {
    case 'Exists': return true;
    case 'Forall': return hasExists(T.body);
    case 'Arrow': return hasExists(T.from) || hasExists(T.to);
    case 'Prod': case 'Sum': return hasExists(T.left) || hasExists(T.right);
    case 'Record': return T.fields.some((f) => hasExists(f.type));
    default: return false;
  }
}

// ---------- representation independence ----------

type Base = 'X' | 'Nat' | 'Bool' | 'Unit';
export interface Op { label: string; args: Base[]; result: Base }

/** The operations of a package type ∃X. {l: A₁ → … → R, …}, when every Aᵢ and R is X, Nat, Bool or Unit. */
export function signature(T: Type): { ops: Op[]; skipped: string[] } | { error: string } {
  if (T.tag !== 'Exists') return { error: 'not an existential type' };
  if (T.body.tag !== 'Record') return { error: 'the type of the operations is not a record {…}' };
  const X = T.name;
  const base = (U: Type): Base | null => U.tag === 'Var' ? (U.name === X ? 'X' : null)
    : U.tag === 'Nat' || U.tag === 'Bool' || U.tag === 'Unit' ? U.tag : null;
  const ops: Op[] = [], skipped: string[] = [];
  for (const f of T.body.fields) {
    const args: Base[] = [];
    let U = f.type, ok = true;
    while (U.tag === 'Arrow') {
      const a = base(U.from);
      if (!a) { ok = false; break; }
      args.push(a);
      U = U.to;
    }
    const r = ok ? base(U) : null;
    if (r) ops.push({ label: f.label, args, result: r });
    else skipped.push(f.label);
  }
  return { ops, skipped };
}

/** A seeded random generator (mulberry32). */
function rng(seed: number) {
  let a = seed >>> 0;
  return () => {
    a = (a + 0x6d2b79f5) >>> 0;
    let t = a;
    t = Math.imul(t ^ (t >>> 15), t | 1);
    t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  };
}

export type Observed =
  | { status: 'agree'; clients: number; examples: Term[] }
  | { status: 'differ'; client: Term; results: { name: string; value: string }[] }
  | { status: 'untestable'; reason: string };

const LIMITS = { maxSteps: 5000, maxSize: 5000, maxWork: 400_000 };

/** The result of a run, as text. */
function outcome(r: Run): string {
  return r.outcome === 'value' ? print(r.final) : r.outcome === 'stuck' ? 'stuck' : 'no answer';
}

/**
 * Run random clients against packages of the same type ∃X. {…}. A client opens the package,
 * builds values of type X with the operations and observes one with an operation that returns
 * Nat, Bool or Unit. Clients grow from one operation to eight; if some tell the packages apart, the smallest one is returned.
 * A client that runs out of steps on some package is skipped.
 */
export function observe(names: string[], T: Type, defs: Defs, trials = 300, seed = 1): Observed {
  const sig = signature(T);
  if ('error' in sig) return { status: 'untestable', reason: sig.error };
  const { ops } = sig;
  const makers = ops.filter((o) => o.result === 'X');
  const observers = ops.filter((o) => o.result !== 'X');
  if (!observers.length) return { status: 'untestable', reason: 'no operation returns Nat, Bool or Unit, so a client can\'t observe anything' };
  if (!makers.some((o) => !o.args.includes('X')) && observers.every((o) => o.args.includes('X'))) {
    return { status: 'untestable', reason: 'no operation makes a value of the abstract type from scratch' };
  }
  const rnd = rng(seed);
  const pick = <T>(xs: readonly T[]): T => xs[Math.floor(rnd() * xs.length)];
  const m = 'm';
  const seen = new Set<string>();
  const examples: Term[] = [];
  let tried = 0;
  let best: Observed & { status: 'differ' } | null = null;
  for (let i = 0; i < trials; i++) {
    const size = 1 + Math.floor((i * 8) / trials);
    const pool: Term[] = [];
    const call = (o: Op): Term | null => {
      if (o.args.includes('X') && !pool.length) return null;
      const args = o.args.map((a): Term => a === 'X' ? pick(pool) : a === 'Nat' ? nat(Math.floor(rnd() * 4))
        : a === 'Bool' ? { tag: rnd() < 0.5 ? 'True' : 'False' } : { tag: 'Unit' });
      return app({ tag: 'Proj', arg: v(m), label: o.label }, ...args);
    };
    for (let k = 0; k < size; k++) {
      const ready = makers.filter((o) => !o.args.includes('X') || pool.length);
      if (!ready.length) break;
      // build on the values made so far, more often than starting afresh
      const using = ready.filter((o) => o.args.includes('X'));
      const t = call(pick(using.length && rnd() < 0.75 ? using : ready));
      if (t) pool.push(t);
      if (pool.length > 1 && rnd() < 0.6) pool.splice(0, pool.length - 1);
    }
    const ready = observers.filter((o) => !o.args.includes('X') || pool.length);
    if (!ready.length) continue;
    const body = call(pick(ready))!;
    const key = print(body);
    if (seen.has(key)) continue;
    seen.add(key);
    const results = names.map((name) => {
      const client: Term = { tag: 'Unpack', tyName: 'X', name: m, value: v(name), body };
      return { name, value: outcome(run(client, 'cbv', defs, LIMITS)) };
    });
    // a run cut off by the step limit observes nothing: skip the client
    if (results.some((r) => r.value === 'no answer')) continue;
    tried++;
    if (results.some((r) => r.value !== results[0].value)) {
      if (!best || key.length < print(best.client).length) best = { status: 'differ', client: body, results };
      continue;
    }
    if (examples.length < 3 || (examples.length < 4 && size > 3)) examples.push(body);
  }
  return best ?? { status: 'agree', clients: tried, examples };
}

/** Group the definitions of the same existential type (that type-checked), for `observe`. */
export function packageGroups(items: { name: string | null; type: Type | null }[]): { type: Type; names: string[] }[] {
  const groups: { type: Type; names: string[] }[] = [];
  for (const it of items) {
    if (!it.name || it.type?.tag !== 'Exists') continue;
    const g = groups.find((g) => typeEq(g.type, it.type!));
    if (g) g.names.push(it.name);
    else groups.push({ type: it.type, names: [it.name] });
  }
  return groups;
}
