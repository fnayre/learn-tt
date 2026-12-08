// The continuation-passing style (CPS) transform, typed (chapter 7).
//
// A term t : T becomes a term ⟦t⟧ : (⟦T⟧ → R) → R that, instead of returning its
// value, passes it to a continuation k. R is the "answer type". Types translate as
//
//   ⟦A → B⟧ = ⟦A⟧ → (⟦B⟧ → R) → R        ⟦A × B⟧ = ⟦A⟧ × ⟦B⟧   ⟦A + B⟧ = ⟦A⟧ + ⟦B⟧
//
// and base types to themselves. Read R as ⊥: (X → ⊥) → ⊥ is ¬¬X, and the type
// translation is a double-negation translation of logic. callcc becomes an ordinary
// λ-term, so a classical proof becomes an intuitionistic proof of its translation.
//
// The transform is "one pass" (Danvy and Filinski, 1992): continuations that are known
// when translating are kept as functions of the translator (meta-continuations), so the
// output has no administrative redexes like (λk. k x) (λv. …).

import { type Term, type Type, allNames, app, arrow, lam, v } from './syntax';
import { type Derivation, derive } from './typecheck';

export class CpsError extends Error {}

/** ⟦T⟧ for answer type R. */
export function cpsType(T: Type, R: Type): Type {
  switch (T.tag) {
    case 'Arrow': return arrow(cpsType(T.from, R), arrow(arrow(cpsType(T.to, R), R), R));
    case 'Prod': case 'Sum': return { tag: T.tag, left: cpsType(T.left, R), right: cpsType(T.right, R) };
    case 'Record': return { tag: 'Record', fields: T.fields.map((f) => ({ label: f.label, type: cpsType(f.type, R) })) };
    default: return T;
  }
}

/** Replace the type variable `name` by U. */
export function substType(T: Type, name: string, U: Type): Type {
  switch (T.tag) {
    case 'Var': return T.name === name ? U : T;
    case 'Arrow': return arrow(substType(T.from, name, U), substType(T.to, name, U));
    case 'Prod': case 'Sum': return { tag: T.tag, left: substType(T.left, name, U), right: substType(T.right, name, U) };
    case 'Record': return { tag: 'Record', fields: T.fields.map((f) => ({ label: f.label, type: substType(f.type, name, U) })) };
    case 'Forall': case 'Exists': return T.name === name ? T : { ...T, body: substType(T.body, name, U) };
    default: return T;
  }
}

/** Replace the type variable `name` by U in every annotation of t. */
export function substTypeInTerm(t: Term, name: string, U: Type): Term {
  const ty = (T: Type) => substType(T, name, U);
  const go = (t: Term): Term => {
    switch (t.tag) {
      case 'Var': case 'True': case 'False': case 'Zero': case 'Unit': case 'PolyEq': return t;
      case 'Lam': return { ...t, ann: t.ann && ty(t.ann), body: go(t.body) };
      case 'App': return { tag: 'App', fn: go(t.fn), arg: go(t.arg) };
      case 'If': return { tag: 'If', cond: go(t.cond), then: go(t.then), else: go(t.else) };
      case 'Succ': case 'Pred': case 'IsZero': case 'Fst': case 'Snd': case 'Fix': case 'CallCC': return { tag: t.tag, arg: go(t.arg) };
      case 'Inl': case 'Inr': return { ...t, arg: go(t.arg), ann: t.ann && ty(t.ann) };
      case 'Absurd': case 'Abort': return { ...t, arg: go(t.arg), ann: ty(t.ann) };
      case 'Proj': return { ...t, arg: go(t.arg) };
      case 'Pair': return { tag: 'Pair', fst: go(t.fst), snd: go(t.snd) };
      case 'Case': return { ...t, scrut: go(t.scrut), left: go(t.left), right: go(t.right) };
      case 'Record': return { tag: 'Record', fields: t.fields.map((f) => ({ label: f.label, term: go(f.term) })) };
      case 'Let': return { ...t, value: go(t.value), body: go(t.body) };
      case 'TAbs': return { ...t, body: go(t.body) };
      case 'TApp': return { tag: 'TApp', fn: go(t.fn), arg: ty(t.arg) };
      case 'Pack': return { tag: 'Pack', witness: ty(t.witness), arg: go(t.arg), ann: ty(t.ann) };
      case 'Unpack': return { ...t, value: go(t.value), body: t.tyName === name ? t.body : go(t.body) };
      default: return t; // chapter 13's constructs don't appear in the control level
    }
  };
  return go(t);
}

/** Does the type variable `name` occur in T? */
function mentions(T: Type, name: string): boolean {
  switch (T.tag) {
    case 'Var': return T.name === name;
    case 'Arrow': return mentions(T.from, name) || mentions(T.to, name);
    case 'Prod': case 'Sum': return mentions(T.left, name) || mentions(T.right, name);
    case 'Record': return T.fields.some((f) => mentions(f.type, name));
    default: return false;
  }
}

/** Every type variable name used in a term's annotations. */
function typeNames(t: Term): Set<string> {
  const out = new Set<string>();
  for (const m of JSON.stringify(t).matchAll(/"tag":"Var","name":"([^"]+)"/g)) out.add(m[1]);
  return out; // term variables are matched too: harmless, it only avoids more names
}

/** A continuation during translation: either a known function of the translator, or a variable of the output. */
interface Cont {
  /** The term that passes the value v to this continuation. */
  apply(v: Term): Term;
  /** This continuation as a term of type ⟦T⟧ → R. */
  reify(): Term;
}

export interface CpsResult {
  /** ⟦t⟧ = λk. …, of type (⟦T⟧ → R) → R. */
  term: Term;
  /** The type of the source term. */
  source: Type;
  /** ⟦T⟧. */
  target: Type;
  /** The name of the answer type variable (R, unless the program already uses R). */
  answer: string;
}

/** The CPS transform of a closed, well-typed term. Throws CpsError for constructs it doesn't handle (fix, records). */
export function cps(t: Term): CpsResult {
  const d = derive(t);
  if (!d.type) throw new CpsError('the term is not well typed');
  const tnames = typeNames(t);
  let answer = 'R';
  for (let i = 1; tnames.has(answer); i++) answer = `R${i}`;
  const R: Type = { tag: 'Var', name: answer };
  const ty = (T: Type) => cpsType(T, R);

  const used = allNames(t);
  const fresh = (base: string) => {
    let x = base;
    for (let i = 1; used.has(x); i++) x = `${base}${i}`;
    used.add(x);
    return x;
  };
  const varCont = (k: string): Cont => ({ apply: (x) => app(v(k), x), reify: () => v(k) });
  const metaCont = (T: Type, f: (x: Term) => Term, base = 'v'): Cont => ({
    apply: f,
    reify: () => { const x = fresh(base); return lam(x, f(v(x)), ty(T)); },
  });
  /** Use K more than once: bind it to a variable first, unless it already is one. */
  const share = (K: Cont, body: (K: Cont) => Term): Term => {
    const r = K.reify();
    if (r.tag === 'Var') return body(K);
    const j = fresh('j');
    return { tag: 'Let', name: j, value: r, body: body(varCont(j)) };
  };

  const go = (d: Derivation, K: Cont): Term => {
    const t = d.term, T = d.type!, p = d.premises;
    switch (t.tag) {
      case 'Var': case 'True': case 'False': case 'Zero': case 'Unit':
        return K.apply(t);
      case 'Lam': {
        if (T.tag !== 'Arrow') throw new CpsError('unexpected type');
        const k = fresh('k');
        return K.apply(lam(t.param, lam(k, go(p[0], varCont(k)), arrow(ty(T.to), R)), ty(T.from)));
      }
      case 'App': {
        return go(p[0], metaCont(p[0].type!, (f) => go(p[1], metaCont(p[1].type!, (a) => app(f, a, K.reify()), 'a')), 'f'));
      }
      case 'Succ': case 'Pred': case 'IsZero': case 'Fst': case 'Snd':
        return go(p[0], metaCont(p[0].type!, (x) => K.apply({ tag: t.tag, arg: x } as Term)));
      case 'Inl': case 'Inr':
        return go(p[0], metaCont(p[0].type!, (x) => K.apply({ tag: t.tag, arg: x, ann: t.ann && ty(t.ann) })));
      case 'Absurd':
        return go(p[0], metaCont(p[0].type!, (x) => ({ tag: 'Absurd', arg: x, ann: R })));
      case 'Pair':
        return go(p[0], metaCont(p[0].type!, (x) => go(p[1], metaCont(p[1].type!, (y) => K.apply({ tag: 'Pair', fst: x, snd: y })))));
      case 'If':
        return go(p[0], metaCont(p[0].type!, (b) => share(K, (K2) => ({ tag: 'If', cond: b, then: go(p[1], K2), else: go(p[2], K2) })), 'b'));
      case 'Case':
        return go(p[0], metaCont(p[0].type!, (s) => share(K, (K2) => ({ ...t, scrut: s, left: go(p[1], K2), right: go(p[2], K2) })), 's'));
      case 'Let':
        return go(p[0], metaCont(p[0].type!, (x) => ({ tag: 'Let', name: t.name, value: x, body: go(p[1], K) })));
      case 'CallCC': {
        // callcc f  ↦  f applied to the current continuation, reified as a function that ignores its own continuation
        const A = T, FT = p[0].type!;
        if (FT.tag !== 'Arrow' || FT.from.tag !== 'Arrow') throw new CpsError('unexpected type');
        const B = FT.from.to;
        return go(p[0], metaCont(FT, (f) => share(K, (K2) => {
          const a = fresh('a'), k2 = fresh('k');
          const reified = lam(a, lam(k2, K2.apply(v(a)), arrow(ty(B), R)), ty(A));
          return app(f, reified, K2.reify());
        }), 'f'));
      }
      default:
        throw new CpsError(`the CPS tab doesn't translate ${t.tag === 'Fix' ? 'fix' : t.tag === 'Record' || t.tag === 'Proj' ? 'records' : t.tag}`);
    }
  };
  const k = fresh('k');
  const body = go(d, varCont(k));
  return { term: lam(k, body, arrow(ty(d.type), R)), source: d.type, target: ty(d.type), answer };
}

/** Can the CPS program be run by giving it the identity continuation (⟦T⟧ = T, with no R inside)? */
export function runnable(r: CpsResult): boolean {
  return !mentions(r.target, r.answer) && r.target.tag !== 'Empty';
}

/** The CPS term applied to the identity continuation, with R := ⟦T⟧. */
export function withIdentity(r: CpsResult): Term {
  const T = r.target;
  const t = substTypeInTerm(r.term, r.answer, T);
  return app(t, lam('x', v('x'), T));
}
