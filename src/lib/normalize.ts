// Full reduction in any order, for chapter 5 (normalization).
//
// Evaluation strategies pick one redex; here we list *all* of them, anywhere in the
// term (including under λ), so the reader can choose. Each β-redex has a *degree*,
// the height of its λ's type. Turing's argument for weak normalization reduces the
// rightmost redex of maximal degree: that never copies or creates a redex of that
// degree, so the pair (maximal degree, number of redexes of that degree) decreases.

import type { Program } from './parser';
import { type Path, type Renaming, type Term, type Type, binders, children, numeralValue, replaceAt, size, subst } from './syntax';
import { type Ctx, typeOf } from './typecheck';

/** ∂(base) = 1, ∂(A → B) = max(∂A, ∂B) + 1 (and the same for ×, +). */
export function typeDegree(T: Type): number {
  switch (T.tag) {
    case 'Arrow': return Math.max(typeDegree(T.from), typeDegree(T.to)) + 1;
    case 'Prod': case 'Sum': return Math.max(typeDegree(T.left), typeDegree(T.right)) + 1;
    case 'Record': return Math.max(0, ...T.fields.map((f) => typeDegree(f.type))) + 1;
    default: return 1;
  }
}

export interface Redex {
  path: Path;
  rule: string;
  /** For β-redexes: the degree of the λ's type. 0 for other redexes. */
  degree: number;
  reduct: Term;
  renamings: Renaming[];
}

/** If `t` itself is a redex (in full reduction: any position, arguments not necessarily values). */
function contractHere(t: Term, ctx: Ctx): Omit<Redex, 'path'> | null {
  const renamings: Renaming[] = [];
  switch (t.tag) {
    case 'App': {
      if (t.fn.tag !== 'Lam') return null;
      const T = typeOf(t.fn, ctx);
      return { rule: 'β', degree: T ? typeDegree(T) : 0, reduct: subst(t.fn.body, t.fn.param, t.arg, renamings), renamings };
    }
    case 'If':
      if (t.cond.tag === 'True') return { rule: 'E-IfTrue', degree: 0, reduct: t.then, renamings };
      if (t.cond.tag === 'False') return { rule: 'E-IfFalse', degree: 0, reduct: t.else, renamings };
      return null;
    case 'Pred':
      if (t.arg.tag === 'Zero') return { rule: 'E-PredZero', degree: 0, reduct: t.arg, renamings };
      if (t.arg.tag === 'Succ' && numeralValue(t.arg.arg) !== null) return { rule: 'E-PredSucc', degree: 0, reduct: t.arg.arg, renamings };
      return null;
    case 'IsZero':
      if (t.arg.tag === 'Zero') return { rule: 'E-IszeroZero', degree: 0, reduct: { tag: 'True' }, renamings };
      if (t.arg.tag === 'Succ' && numeralValue(t.arg.arg) !== null) return { rule: 'E-IszeroSucc', degree: 0, reduct: { tag: 'False' }, renamings };
      return null;
    // pairs, sums and let (chapter 6): an introduction immediately followed by its elimination
    case 'Fst': case 'Snd':
      if (t.arg.tag !== 'Pair') return null;
      return { rule: t.tag === 'Fst' ? 'E-PairBeta1' : 'E-PairBeta2', degree: 0, reduct: t.tag === 'Fst' ? t.arg.fst : t.arg.snd, renamings };
    case 'Case': {
      const s = t.scrut;
      if (s.tag === 'Inl') return { rule: 'E-CaseInl', degree: 0, reduct: subst(t.left, t.lx, s.arg, renamings), renamings };
      if (s.tag === 'Inr') return { rule: 'E-CaseInr', degree: 0, reduct: subst(t.right, t.rx, s.arg, renamings), renamings };
      return null;
    }
    case 'Let':
      return { rule: 'E-LetV', degree: 0, reduct: subst(t.body, t.name, t.value, renamings), renamings };
    default:
      return null;
  }
}

/** Every redex of `t`, in the order of their positions in the printed term (outer before inner, left before right). */
export function redexes(t: Term, ctx: Ctx = []): Redex[] {
  const out: Redex[] = [];
  const go = (t: Term, ctx: Ctx, path: Path) => {
    const r = contractHere(t, ctx);
    if (r) out.push({ path, ...r });
    const bs = binders(t);
    children(t).forEach((c, i) => {
      let inner = ctx;
      if (t.tag === 'Lam' && t.ann) inner = [...ctx, [t.param, t.ann]];
      else if (bs[i] !== null && t.tag !== 'Lam') {
        // let and case: the bound variable's type comes from the bound term
        const S = t.tag === 'Let' ? typeOf(t.value, ctx) : t.tag === 'Case' ? typeOf(t.scrut, ctx) : null;
        const U = t.tag === 'Case' && S && S.tag === 'Sum' ? (i === 1 ? S.left : S.right) : S;
        if (U) inner = [...ctx, [bs[i]!, U]];
      }
      go(c, inner, [...path, i]);
    });
  };
  go(t, ctx, []);
  return out;
}

export function contract(t: Term, r: Redex): Term {
  return replaceAt(t, r.path, r.reduct);
}

/** Turing's choice: among the redexes of maximal degree, the rightmost one (no other one is inside it). */
export function turingChoice(rs: Redex[]): Redex | null {
  if (!rs.length) return null;
  const d = Math.max(...rs.map((r) => r.degree));
  return [...rs].reverse().find((r) => r.degree === d)!;
}

export interface Measure {
  size: number;
  redexes: number;
  /** The maximal degree of a β-redex (0 if there is none). */
  degree: number;
  /** How many β-redexes have that degree. */
  count: number;
}

export function measure(t: Term, rs: Redex[] = redexes(t)): Measure {
  const beta = rs.filter((r) => r.rule === 'β');
  const degree = Math.max(0, ...beta.map((r) => r.degree));
  return { size: size(t), redexes: rs.length, degree, count: beta.filter((r) => r.degree === degree).length };
}

/** (d, n) < (d', n') lexicographically. */
export const measureLess = (a: Measure, b: Measure) => a.degree < b.degree || (a.degree === b.degree && a.count < b.count);

/** A key that is equal for α-equivalent terms (bound variables replaced by de Bruijn indices). */
export function alphaKey(t: Term): string {
  const go = (t: Term, env: string[]): string => {
    if (t.tag === 'Var') {
      const i = env.lastIndexOf(t.name);
      return i < 0 ? t.name : '#' + (env.length - 1 - i);
    }
    const data = t.tag === 'Lam' ? JSON.stringify(t.ann) : t.tag === 'Inl' || t.tag === 'Inr' || t.tag === 'Absurd' || t.tag === 'Abort' ? JSON.stringify(t.ann)
      : t.tag === 'Proj' ? t.label : t.tag === 'Record' ? t.fields.map((f) => f.label).join(',') : '';
    const bs = binders(t);
    return `${t.tag}${data}(${children(t).map((c, i) => go(c, bs[i] === null ? env : [...env, bs[i]!])).join(' ')})`;
  };
  return go(t, []);
}

export interface Exploration {
  /** Distinct terms (up to α) reachable from the start, including it. */
  states: number;
  /** Length of the shortest and of the longest reduction sequence to a normal form. */
  shortest: number;
  longest: number;
  /** Distinct normal forms reached (confluence says: one). */
  normalForms: Term[];
  /** False if the exploration stopped at the state limit. */
  complete: boolean;
}

/** Explore every way of reducing `t`. Assumes termination (true for well-typed STLC terms); stops after `maxStates`. */
export function explore(t: Term, maxStates = 3000): Exploration {
  const info = new Map<string, { short: number; long: number }>();
  const normal = new Map<string, Term>();
  let complete = true;
  const visit = (t: Term, key: string): { short: number; long: number } => {
    const known = info.get(key);
    if (known) return known;
    if (info.size >= maxStates) { complete = false; return { short: 0, long: 0 }; }
    const placeholder = { short: 0, long: 0 };
    info.set(key, placeholder); // guards against cycles, which typed terms don't have
    const rs = redexes(t);
    if (!rs.length) { normal.set(key, t); return placeholder; }
    let short = Infinity, long = 0;
    for (const r of rs) {
      const u = contract(t, r);
      const res = visit(u, alphaKey(u));
      short = Math.min(short, res.short + 1);
      long = Math.max(long, res.long + 1);
    }
    placeholder.short = short; placeholder.long = long;
    return placeholder;
  };
  const res = visit(t, alphaKey(t));
  return { states: info.size, shortest: res.short, longest: res.long, normalForms: [...normal.values()], complete };
}

/** The program's final expression with every definition substituted in. */
export function inlineDefs(prog: Program): Term | null {
  if (!prog.main) return null;
  let t = prog.main.term;
  for (const d of [...prog.defs].reverse()) t = subst(t, d.name, d.term);
  return t;
}
