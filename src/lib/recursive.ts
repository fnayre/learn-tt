// Recursive types (chapter 14).
//
// A recursive type μX. T stands for its own unfolding [X := μX. T] T. Read all the way, it is
// an infinite tree: μL. Unit + Nat × L is Unit + Nat × (Unit + Nat × (Unit + Nat × …)).
//
// - Iso-recursive types (the default): μX. T and its unfolding are different types, and the
//   program converts between them with `fold` and `unfold` (T-Fold and T-Unfold, in typecheck.ts).
// - Equi-recursive types: the two are the same type. The type checker then has to decide when two
//   types are equal as infinite trees. `equiRec` does it coinductively: to prove S ≡ T when one of
//   them is a μ, assume S ≡ T and check the unfolding; meeting the same question again further up
//   closes a cycle, and a cycle is a proof (Amadio and Cardelli's algorithm, for equality).

import { printType } from './print';
import { type Term, type Type, arrow, children, substTy, tvar, typeEq, withChildren } from './syntax';
import type { SubDerivation } from './subtype';
import type { Derivation } from './typecheck';

const show = (T: Type) => printType(T);
type Mu = Type & { tag: 'Mu' };

/** The unfolding [X := μX. T] T of μX. T. */
export const unfoldMu = (M: Mu): Type => substTy(M.body, M.name, M);

/**
 * Unfold the μs at the head of T, until it shows a constructor (→, ×, +, a record, …).
 * A non-contractive type like μX. X has no such head: then T is returned as it is.
 */
export function unfoldHead(T: Type): Type {
  for (let i = 0; T.tag === 'Mu' && i < 20; i++) {
    if (contractiveError(T)) return T;
    T = unfoldMu(T);
  }
  return T;
}

/**
 * μX. T is contractive when T, after any μs at its head, is not X itself (nor one of those μs'
 * variables). μX. X and μX. μY. X are not: unfolding them gives them back, and never a constructor.
 * Returns an error for the first μ that is not contractive, or null.
 */
export function contractiveError(T: Type): string | null {
  switch (T.tag) {
    case 'Mu': {
      const names = [T.name];
      let b = T.body;
      while (b.tag === 'Mu') { names.push(b.name); b = b.body; }
      if (b.tag === 'Var' && names.includes(b.name)) {
        return `${show(T)} is not a type: it is not contractive. Unfolding it gives back a μ, never a constructor, so it describes nothing (put ${b.name} under a →, ×, + or record)`;
      }
      return contractiveError(T.body);
    }
    case 'Arrow': return contractiveError(T.from) ?? contractiveError(T.to);
    case 'Prod': case 'Sum': return contractiveError(T.left) ?? contractiveError(T.right);
    case 'Record': for (const f of T.fields) { const e = contractiveError(f.type); if (e) return e; } return null;
    default: return null;
  }
}

/** T as an infinite tree, cut at `depth` constructors: the parts below are shown as …. */
export function unroll(T: Type, depth: number): Type {
  const cut = tvar('…');
  const go = (T: Type, n: number): Type => {
    if (T.tag === 'Mu') { const U = unfoldHead(T); return U.tag === 'Mu' ? T : go(U, n); }
    if (T.tag === 'Arrow' || T.tag === 'Prod' || T.tag === 'Sum' || T.tag === 'Record') {
      if (n <= 0) return cut;
      if (T.tag === 'Arrow') return arrow(go(T.from, n - 1), go(T.to, n - 1));
      if (T.tag === 'Record') return { tag: 'Record', fields: T.fields.map((f) => ({ label: f.label, type: go(f.type, n - 1) })) };
      return { tag: T.tag, left: go(T.left, n - 1), right: go(T.right, n - 1) };
    }
    return T;
  };
  return go(T, depth);
}

const SHAPE: Partial<Record<Type['tag'], string>> = {
  Bool: 'Bool', Nat: 'Nat', Unit: 'Unit', Arrow: 'a function type', Prod: 'a product', Sum: 'a sum', Record: 'a record type', Var: 'a type variable',
};

export interface EquiOptions {
  /** How many rules the search may apply before giving up. */
  budget?: number;
}

/**
 * S ≡ T for equi-recursive types: are they the same infinite tree? The derivation's rules:
 * Q-Refl (the same type, written the same way), Q-MuL and Q-MuR (unfold a μ on the left or the
 * right, assuming the goal), Q-Assume (the goal was assumed further down: a cycle),
 * Q-Arrow, Q-Prod, Q-Sum and Q-Rcd (compare the parts).
 */
export function equiRec(S: Type, T: Type, opts: EquiOptions = {}): SubDerivation {
  const fuel = { n: opts.budget ?? 400 };
  const go = (S: Type, T: Type, assumed: readonly (readonly [Type, Type])[], depth: number): SubDerivation => {
    const node = (rule: string, ok: boolean | null, premises: SubDerivation[] = [], extra: Partial<SubDerivation> = {}): SubDerivation =>
      ({ rule, ctx: [], sub: S, sup: T, ok, premises, rel: '≡', ...extra });
    if (--fuel.n < 0 || depth > 60) return node('…', null, [], { error: 'the search gave up' });
    const all = (rule: string, ps: SubDerivation[]) => node(rule, ps.some((p) => p.ok === null) ? null : ps.every((p) => p.ok), ps);

    if (typeEq(S, T)) return node('Q-Refl', true);
    if (assumed.some(([a, b]) => typeEq(a, S) && typeEq(b, T))) {
      return node('Q-Assume', true, [], { side: 'assumed below: a cycle' });
    }
    const A = [...assumed, [S, T] as const];
    for (const [M, rule] of [[S, 'Q-MuL'], [T, 'Q-MuR']] as const) {
      if (M.tag !== 'Mu') continue;
      const e = contractiveError(M);
      if (e) return node(rule, false, [], { error: e });
      const p = rule === 'Q-MuL' ? go(unfoldMu(M), T, A, depth + 1) : go(S, unfoldMu(M), A, depth + 1);
      return node(rule, p.ok, [p]);
    }
    if (S.tag === 'Arrow' && T.tag === 'Arrow') return all('Q-Arrow', [go(S.from, T.from, A, depth + 1), go(S.to, T.to, A, depth + 1)]);
    if ((S.tag === 'Prod' || S.tag === 'Sum') && T.tag === S.tag) {
      return all(S.tag === 'Prod' ? 'Q-Prod' : 'Q-Sum', [go(S.left, T.left, A, depth + 1), go(S.right, (T as typeof S).right, A, depth + 1)]);
    }
    if (S.tag === 'Record' && T.tag === 'Record') {
      const same = S.fields.length === T.fields.length && S.fields.every((f, i) => f.label === T.fields[i].label);
      if (!same) return node('Q-Rcd', false, [], { error: `${show(S)} and ${show(T)} don't have the same fields` });
      return all('Q-Rcd', S.fields.map((f, i) => go(f.type, T.fields[i].type, A, depth + 1)));
    }
    const why = S.tag === T.tag ? 'they are different types' : `${SHAPE[S.tag] ?? show(S)} is never the same as ${SHAPE[T.tag] ?? show(T)}`;
    return node('—', false, [], { error: `${show(S)} ≢ ${show(T)}: ${why}` });
  };
  return go(S, T, [], 0);
}

export const isEquiEqual = (S: Type, T: Type) => equiRec(S, T).ok === true;

/** The equivalences S ≡ T that a typing derivation relied on (equi-recursive mode), with the term each one is about. */
export function equivalences(d: Derivation, out: { term: Derivation['term']; d: SubDerivation }[] = []): { term: Derivation['term']; d: SubDerivation }[] {
  for (const s of d.subs ?? []) if (s.rel === '≡') out.push({ term: d.term, d: s });
  for (const p of d.premises) equivalences(p, out);
  return out;
}

/** The term without its folds and unfolds: an iso-recursive program read as an equi-recursive one. */
export function eraseFolds(t: Term): Term {
  if (t.tag === 'Fold' || t.tag === 'Unfold') return eraseFolds(t.arg);
  return withChildren(t, children(t).map(eraseFolds));
}

/** Apply f to every type annotation in t (λ, inl, inr, fold): e.g. to fold type abbreviations back, for display. */
export function mapAnnotations(t: Term, f: (T: Type) => Type): Term {
  const kids = children(t).map((c) => mapAnnotations(c, f));
  const u = withChildren(t, kids);
  switch (u.tag) {
    case 'Lam': return u.ann ? { ...u, ann: f(u.ann) } : u;
    case 'Inl': case 'Inr': return u.ann ? { ...u, ann: f(u.ann) } : u;
    case 'Fold': return { ...u, ann: f(u.ann) };
    default: return u;
  }
}
