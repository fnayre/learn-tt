// Pretty-printing with minimal parentheses.

import { type Path, type Term, type Type, numeralValue } from './syntax';

export function printType(t: Type, ascii = false): string {
  const arrow = ascii ? ' -> ' : ' → ';
  const go = (t: Type, left: boolean): string => {
    if (t.tag !== 'Arrow') return t.tag;
    const s = go(t.from, true) + arrow + go(t.to, false);
    return left ? `(${s})` : s;
  };
  return go(t, false);
}

export interface PrintOptions {
  /** Use `\` and `->` instead of `λ` and `→`, so the output parses back. */
  ascii?: boolean;
  /** A subterm to mark: its position in the output is reported by `printMarked`. */
  mark?: Path;
}

const OPEN = '\u0001', CLOSE = '\u0002';

// Precedence: 0 = λ and if (they extend to the right), 1 = application, 2 = atom.
function render(t: Term, opts: PrintOptions): string {
  const lambda = opts.ascii ? '\\' : 'λ';
  const mark = opts.mark;
  const isMark = (path: Path) => !!mark && mark.length === path.length && mark.every((x, i) => x === path[i]);

  const go = (t: Term, prec: number, path: Path): string => {
    const s = raw(t, prec, path);
    return isMark(path) ? OPEN + s + CLOSE : s;
  };

  const raw = (t: Term, prec: number, path: Path): string => {
    switch (t.tag) {
      case 'Var': return t.name;
      case 'True': return 'true';
      case 'False': return 'false';
      case 'Zero': return '0';
      case 'Lam': {
        let s: string;
        if (t.ann) {
          s = `${lambda}${t.param}:${printType(t.ann, opts.ascii)}. ${go(t.body, 0, [...path, 0])}`;
        } else {
          // λx. λy. b is printed λx y. b (unless the inner λ is the marked subterm)
          const params = [t.param];
          let body = t.body, bodyPath = [...path, 0];
          while (body.tag === 'Lam' && !body.ann && !isMark(bodyPath)) {
            params.push(body.param);
            body = body.body;
            bodyPath = [...bodyPath, 0];
          }
          s = `${lambda}${params.join(' ')}. ${go(body, 0, bodyPath)}`;
        }
        return prec > 0 ? `(${s})` : s;
      }
      case 'If': {
        const s = `if ${go(t.cond, 0, [...path, 0])} then ${go(t.then, 0, [...path, 1])} else ${go(t.else, 0, [...path, 2])}`;
        return prec > 0 ? `(${s})` : s;
      }
      case 'App': {
        const s = `${go(t.fn, 1, [...path, 0])} ${go(t.arg, 2, [...path, 1])}`;
        return prec > 1 ? `(${s})` : s;
      }
      case 'Succ': case 'Pred': case 'IsZero': {
        const n = numeralValue(t);
        if (n !== null) return String(n);
        const kw = t.tag === 'Succ' ? 'succ' : t.tag === 'Pred' ? 'pred' : 'iszero';
        const s = `${kw} ${go(t.arg, 2, [...path, 0])}`;
        return prec > 1 ? `(${s})` : s;
      }
    }
  };
  return go(t, 0, []);
}

export function print(t: Term, opts: PrintOptions = {}): string {
  return render(t, { ...opts, mark: undefined });
}

/** Print `t`, and report where the subterm at `path` is in the output (`start`..`end`). */
export function printMarked(t: Term, path: Path, opts: PrintOptions = {}): { text: string; start: number; end: number } {
  const s = render(t, { ...opts, mark: path });
  const start = s.indexOf(OPEN), end = s.indexOf(CLOSE);
  if (start < 0) return { text: s, start: -1, end: -1 };
  return { text: s.replace(OPEN, '').replace(CLOSE, ''), start, end: end - 1 };
}

export function printContext(ctx: readonly (readonly [string, Type])[]): string {
  return ctx.map(([x, t]) => `${x}:${printType(t)}`).join(', ');
}
