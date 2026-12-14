// Chapter 20: inductive types.
//
// A data declaration introduces a type (or a family of types), its constructors, and its
// eliminator:
//
//   data List (A : Type) : Type where
//     | nil : List A
//     | cons : (x : A) -> (xs : List A) -> List A
//
// declares List : Type -> Type, nil : (A : Type) -> List A, cons : (A : Type) -> A -> List A -> List A,
// and elimList, whose type is the induction principle of lists:
//
//   elimList : (A : Type) -> (P : List A -> Type)
//     -> (on_nil : P (nil A))
//     -> (on_cons : (x : A) -> (xs : List A) -> P xs -> P (cons A x xs))
//     -> (l : List A) -> P l
//
// The eliminator computes by ι-reduction: applied to a constructor, it takes that constructor's
// case, with the fields, and the eliminator applied again to each recursive field. A field may only
// hold the type being defined in a strictly positive position (the positivity check); otherwise
// the eliminator would let programs loop, and prove Empty.
//
// The constants are `Const` terms, which carry the declaration with them, so that computing needs
// nothing else. This module builds their types and their computation rule; the parser and the
// checker are in pi.ts.

import { type ConstInfo, type DTerm, type DataSig, KIND, TYPE, dapp, dv, freeVars, fresh, pi, printD, subst, substMany } from './pi';

/** The name of a constant. */
export function constName(info: ConstInfo): string {
  return info.kind === 'type' ? info.data.name : info.kind === 'elim' ? info.data.elim : info.data.cons[info.con!].name;
}

export const mkConst = (info: ConstInfo): DTerm => ({ tag: 'Const', name: constName(info), info });
export const typeConst = (data: DataSig) => mkConst({ kind: 'type', data });
export const conConst = (data: DataSig, con: number) => mkConst({ kind: 'con', data, con });
export const elimConst = (data: DataSig) => mkConst({ kind: 'elim', data });

/** How many arguments a constant takes before it can compute, or before it is a value of its type. */
export function constArity(info: ConstInfo): number {
  const d = info.data;
  switch (info.kind) {
    case 'type': return d.params.length + d.indices.length;
    case 'con': return d.params.length + d.cons[info.con!].fields.length;
    case 'elim': return d.params.length + 1 + d.cons.length + d.indices.length + 1;
  }
}

/** A term as a head applied to arguments: f a b is f with [a, b]. */
export function spineOf(t: DTerm): { head: DTerm; args: DTerm[] } {
  const args: DTerm[] = [];
  while (t.tag === 'App') { args.unshift(t.arg); t = t.fn; }
  return { head: t, args };
}

/** Does the type being declared occur in a term? */
export function mentions(t: DTerm, data: DataSig): boolean {
  if (t.tag === 'Const') return t.info.kind === 'type' && t.info.data.name === data.name;
  switch (t.tag) {
    case 'Pi': case 'Sigma': return mentions(t.dom, data) || mentions(t.cod, data);
    case 'Lam': return (!!t.ann && mentions(t.ann, data)) || mentions(t.body, data);
    case 'App': return mentions(t.fn, data) || mentions(t.arg, data);
    case 'Pair': return mentions(t.fst, data) || mentions(t.snd, data);
    case 'Fst': case 'Snd': case 'Succ': case 'Absurd': return mentions(t.arg, data);
    case 'If': return mentions(t.cond, data) || mentions(t.then, data) || mentions(t.else, data);
    case 'NatRec': return mentions(t.scrut, data) || mentions(t.zero, data) || mentions(t.succ, data);
    case 'Ann': return mentions(t.term, data) || mentions(t.type, data);
    default: return false;
  }
}

const isTypeConst = (t: DTerm, data: DataSig) => t.tag === 'Const' && t.info.kind === 'type' && t.info.data.name === data.name;

/**
 * A recursive field: its type, after the parameters and the earlier fields are known, is
 * (y1 : B1) -> … -> D ps is. Returns the binders ys and the indices is, or null if the field is not
 * recursive.
 */
export function recursiveField(data: DataSig, type: DTerm): { ys: { name: string; type: DTerm }[]; indices: DTerm[] } | null {
  const ys: { name: string; type: DTerm }[] = [];
  let t = type;
  while (t.tag === 'Pi') { ys.push({ name: t.name, type: t.dom }); t = t.cod; }
  const sp = spineOf(t);
  if (!isTypeConst(sp.head, data) || sp.args.length !== data.params.length + data.indices.length) return null;
  return { ys, indices: sp.args.slice(data.params.length) };
}

/**
 * The strict positivity check, on a field's type (normalized): the type being declared may occur
 * only as the final result of the field's type, (y : B) -> … -> D ps is, with the parameters
 * unchanged, and nowhere in the Bs or in the indices. Returns why not, or null.
 */
export function positivity(data: DataSig, con: string, field: string, type: DTerm): string | null {
  if (!mentions(type, data)) return null;
  const D = data.name;
  let t = type;
  while (t.tag === 'Pi') {
    if (mentions(t.dom, data)) {
      const signs = new Set<boolean>();
      polarities(t.dom, data, false, signs);
      return signs.has(false)
        ? `${D} occurs to the left of an arrow in the type of ${con}'s field ${field}, ${printD(type)}: a negative occurrence. ${D} may only occur as the result of a field's type (strict positivity)`
        : `${D} occurs to the left of two arrows in the type of ${con}'s field ${field}, ${printD(type)}: positive, but not strictly positive. ${D} may only occur as the result of a field's type (strict positivity)`;
    }
    t = t.cod;
  }
  const sp = spineOf(t);
  if (!isTypeConst(sp.head, data))
    return `${D} occurs inside ${printD(t)}, in the type of ${con}'s field ${field}: ${D} may only occur as the result of a field's type, not as an argument of another type (strict positivity)`;
  const ps = sp.args.slice(0, data.params.length), is = sp.args.slice(data.params.length);
  if (ps.some((p, i) => p.tag !== 'Var' || p.name !== data.params[i].name))
    return `in the type of ${con}'s field ${field}, ${D} must be applied to its parameters ${data.params.map((p) => p.name).join(' ')} unchanged`;
  if (is.some((i) => mentions(i, data))) return `${D} occurs in an index of ${D}, in the type of ${con}'s field ${field}`;
  return null;
}

/** The signs of the occurrences of the declared type: true for positive, false for negative (left of an odd number of arrows). */
function polarities(t: DTerm, data: DataSig, positive: boolean, out: Set<boolean>) {
  if (t.tag === 'Pi') { polarities(t.dom, data, !positive, out); polarities(t.cod, data, positive, out); return; }
  if (t.tag === 'Const') { if (isTypeConst(t, data)) out.add(positive); return; }
  if (t.tag === 'App') { polarities(t.fn, data, positive, out); polarities(t.arg, data, positive, out); return; }
  if (mentions(t, data)) out.add(false);
}

/** All the variable names a declaration uses, which the names made up for its eliminator must avoid. */
function namesOf(data: DataSig): Set<string> {
  const s = new Set<string>([data.name, data.elim, ...data.cons.map((c) => c.name)]);
  const add = (b: { name: string; type: DTerm }) => { s.add(b.name); freeVars(b.type, s); };
  data.params.forEach(add);
  data.indices.forEach(add);
  for (const c of data.cons) { c.fields.forEach(add); for (const i of c.result ?? []) freeVars(i, s); }
  return s;
}

/**
 * The names the eliminator's type uses: P for the motive, on_c for the case of constructor c, the
 * indices, and the target.
 */
export function elimNames(data: DataSig) {
  const avoid = namesOf(data);
  const take = (base: string) => { const x = fresh(base, avoid); avoid.add(x); return x; };
  const motive = take('P');
  const cases = data.cons.map((c) => take(`on_${c.name}`));
  // the target: named after the type (l for List), or x or t when that name is taken
  const low = data.name[0].toLowerCase();
  const target = take([low === data.name[0] ? 'x' : low, 'x', 't', 'y'].find((x) => !avoid.has(x)) ?? 'x');
  return { motive, cases, target };
}

/** The type of the motive: (is : indices) -> D ps is -> sort, with the parameters as variables. */
export function motiveType(data: DataSig, sort: 'Type' | 'Kind' | DTerm = 'Type'): DTerm {
  const { target } = elimNames(data);
  const D = dapp(typeConst(data), ...data.params.map((p) => dv(p.name)), ...data.indices.map((i) => dv(i.name)));
  const body = pi(target, D, sort === 'Type' ? TYPE : sort === 'Kind' ? KIND : sort);
  return data.indices.reduceRight((b, i) => pi(i.name, i.type, b), body);
}

/**
 * The type of the case for constructor j: its fields, then an induction hypothesis for each
 * recursive field, then P applied to the constructor's indices and the constructor itself.
 */
export function caseType(data: DataSig, j: number, motive: string): DTerm {
  const c = data.cons[j];
  const P = dv(motive);
  const ihs: DTerm[] = [];
  const avoid = namesOf(data);
  avoid.add(motive);
  for (const f of c.fields) {
    const r = recursiveField(data, f.type);
    if (!r) continue;
    // name the arguments of a function field: (n : Nat) -> P (f n)
    const ys: { name: string; type: DTerm }[] = [];
    const ren = new Map<string, DTerm>();
    for (const y of r.ys) {
      const name = y.name === '_' ? fresh('y', avoid) : y.name;
      if (y.name === '_') avoid.add(name);
      ys.push({ name, type: substMany(y.type, ren) });
      if (y.name !== name) ren.set(y.name, dv(name));
    }
    const inner = dapp(P, ...r.indices.map((i) => substMany(i, ren)), dapp(dv(f.name), ...ys.map((y) => dv(y.name))));
    ihs.push(ys.reduceRight<DTerm>((b, y) => pi(y.name, y.type, b), inner));
  }
  const ps = data.params.map((p) => dv(p.name));
  let body = dapp(P, ...(c.result ?? []), dapp(conConst(data, j), ...ps, ...c.fields.map((f) => dv(f.name))));
  for (let i = ihs.length - 1; i >= 0; i--) body = pi('_', ihs[i], body);
  return c.fields.reduceRight((b, f) => pi(f.name, f.type, b), body);
}

/** The type of the eliminator: the induction principle of the type. */
export function elimType(data: DataSig, sort: 'Type' | 'Kind' | DTerm = 'Type'): DTerm {
  const { motive, cases, target } = elimNames(data);
  const D = dapp(typeConst(data), ...data.params.map((p) => dv(p.name)), ...data.indices.map((i) => dv(i.name)));
  const result = pi(target, D, dapp(dv(motive), ...data.indices.map((i) => dv(i.name)), dv(target)));
  let t = data.indices.reduceRight((b, i) => pi(i.name, i.type, b), result);
  for (let j = data.cons.length - 1; j >= 0; j--) t = pi(cases[j], caseType(data, j, motive), t);
  t = pi(motive, motiveType(data, sort), t);
  return data.params.reduceRight((b, p) => pi(p.name, p.type, b), t);
}

/**
 * ι-reduction: the eliminator, with parameters ps, motive P and cases ms, applied to the
 * constructor j with parameters and fields `fields`, computes to the case ms[j] applied to the
 * fields, and to the eliminator applied again to each recursive field.
 */
export function iota(data: DataSig, j: number, ps: DTerm[], P: DTerm, ms: DTerm[], fields: DTerm[]): DTerm {
  const c = data.cons[j];
  const sub = new Map<string, DTerm>(data.params.map((p, i) => [p.name, ps[i]]));
  const avoid = new Set<string>();
  for (const t of [...ps, P, ...ms, ...fields]) freeVars(t, avoid);
  const recs: DTerm[] = [];
  c.fields.forEach((f, i) => {
    const r = recursiveField(data, f.type);
    if (r) {
      // the field's type, with the parameters and the earlier fields replaced by their values
      let T = substMany(f.type, sub);
      const ys: string[] = [];
      while (T.tag === 'Pi') {
        let y = T.name === '_' ? 'y' : T.name;
        if (avoid.has(y)) y = fresh(y, avoid);
        avoid.add(y);
        ys.push(y);
        T = subst(T.cod, T.name, dv(y));
      }
      const indices = spineOf(T).args.slice(data.params.length);
      const call = dapp(elimConst(data), ...ps, P, ...ms, ...indices, dapp(fields[i], ...ys.map(dv)));
      recs.push(ys.reduceRight<DTerm>((b, y) => ({ tag: 'Lam', name: y, ann: null, body: b }), call));
    }
    sub.set(f.name, fields[i]);
  });
  return dapp(ms[j], ...fields, ...recs);
}

/**
 * If t is the eliminator applied to all its arguments, and its target (computed by `whnfTarget`)
 * is a constructor applied to all its arguments: the result of one ι-step. Otherwise null; `target`
 * is then the computed target, when there is one.
 */
export function iotaStep(t: DTerm, whnfTarget: (u: DTerm) => DTerm): { reduct: DTerm | null; target: DTerm } | null {
  const sp = spineOf(t);
  if (sp.head.tag !== 'Const' || sp.head.info.kind !== 'elim' || sp.args.length !== constArity(sp.head.info)) return null;
  const data = sp.head.info.data;
  const target = whnfTarget(sp.args[sp.args.length - 1]);
  const tsp = spineOf(target);
  if (tsp.head.tag !== 'Const' || tsp.head.info.kind !== 'con' || tsp.head.info.data.name !== data.name || tsp.args.length !== constArity(tsp.head.info))
    return { reduct: null, target };
  const np = data.params.length;
  const ps = sp.args.slice(0, np), P = sp.args[np], ms = sp.args.slice(np + 1, np + 1 + data.cons.length);
  return { reduct: iota(data, tsp.head.info.con!, ps, P, ms, tsp.args.slice(np)), target };
}
