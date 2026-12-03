// Reading results of the untyped λ-calculus back: Church numerals, booleans,
// definitions, and de Bruijn indices.

import { type Defs, run } from './eval';
import { type Term, alphaEq } from './syntax';

/** If `t` is λf. λx. f (f … (f x)), the number of f's. */
export function decodeNumeral(t: Term): number | null {
  if (t.tag !== 'Lam' || t.body.tag !== 'Lam') return null;
  const f = t.param, x = t.body.param;
  if (f === x) return null;
  let b = t.body.body, n = 0;
  while (b.tag === 'App' && b.fn.tag === 'Var' && b.fn.name === f) { b = b.arg; n++; }
  return b.tag === 'Var' && b.name === x ? n : null;
}

/** λt. λf. t is true, λt. λf. f is false. */
export function decodeBool(t: Term): boolean | null {
  if (t.tag !== 'Lam' || t.body.tag !== 'Lam' || t.param === t.body.param) return null;
  const b = t.body.body;
  if (b.tag !== 'Var') return null;
  if (b.name === t.param) return true;
  if (b.name === t.body.param) return false;
  return null;
}

const normalForms = new WeakMap<Defs, Map<string, Term | null>>();

/** The normal form of each definition (cached), or null if it has none within the limits. */
function normalizedDefs(defs: Defs): Map<string, Term | null> {
  let m = normalForms.get(defs);
  if (!m) {
    m = new Map();
    for (const [name, t] of defs) {
      const r = run(t, 'normal', defs, { maxSteps: 2000, maxSize: 2000 });
      m.set(name, r.outcome === 'normal' ? r.final : null);
    }
    normalForms.set(defs, m);
  }
  return m;
}

/** Human-readable readings of a normal form: "the Church numeral 3", "the same as `plus`", … */
export function readBack(t: Term, defs: Defs = new Map()): string[] {
  const out: string[] = [];
  const n = decodeNumeral(t);
  if (n !== null) out.push(`the Church numeral ${n}`);
  const b = decodeBool(t);
  if (b !== null) out.push(`the Church boolean ${b}`);
  const same = [...normalizedDefs(defs)].filter(([, nf]) => nf && alphaEq(nf, t)).map(([name]) => name);
  if (same.length) out.push(`the same as ${same.map((s) => `\`${s}\``).join(', ')}`);
  return out;
}

/**
 * The term with de Bruijn indices: each bound variable becomes the number of λs
 * between it and its binder (0 = the nearest). Free variables keep their names.
 */
export function deBruijn(t: Term): string {
  const go = (t: Term, env: string[], prec: number): string => {
    switch (t.tag) {
      case 'Var': {
        const i = env.lastIndexOf(t.name);
        return i < 0 ? t.name : String(env.length - 1 - i);
      }
      case 'Lam': {
        const s = `λ. ${go(t.body, [...env, t.param], 0)}`;
        return prec > 0 ? `(${s})` : s;
      }
      case 'App': {
        const s = `${go(t.fn, env, 1)} ${go(t.arg, env, 2)}`;
        return prec > 1 ? `(${s})` : s;
      }
      default:
        return '…'; // constants don't occur in the untyped calculus
    }
  };
  return go(t, [], 0);
}
