// Pretty-printing with minimal parentheses.

import { type Kind, type Path, type Term, type Type, numeralValue, toSub, typeEq } from './syntax';

/** A kind: * and K₁ ⇒ K₂ (chapter 12), with ⇒ associating to the right. */
export function printKind(k: Kind, ascii = false): string {
  if (k.tag === 'Star') return '*';
  const from = k.from.tag === 'KArrow' ? `(${printKind(k.from, ascii)})` : '*';
  return `${from} ${ascii ? '=>' : '⇒'} ${printKind(k.to, ascii)}`;
}

/** A type's immediate parts, in the order used by type paths (chapter 12). */
export function typeChildren(T: Type): Type[] {
  switch (T.tag) {
    case 'Arrow': return [T.from, T.to];
    case 'Prod': case 'Sum': return [T.left, T.right];
    case 'Record': return T.fields.map((f) => f.type);
    case 'Forall': case 'Exists': case 'TyLam': case 'Mu': return [T.body];
    case 'TyApp': return [T.fn, T.arg];
    case 'Ref': return [T.arg];
    default: return [];
  }
}

// Type precedence: → (0) < + (1) < × (2) < application of a type operator (3) < atoms (4).
// →, + and × associate to the right, application to the left.
export function printType(t: Type, ascii = false): string {
  return renderType(t, ascii);
}

/** Print T, and report where the part at `path` (see `typeChildren`) is in the output. */
export function printTypeMarked(T: Type, path: number[], ascii = false): { text: string; start: number; end: number } {
  const s = renderType(T, ascii, path);
  const start = s.indexOf(OPEN), end = s.indexOf(CLOSE);
  if (start < 0) return { text: s, start: -1, end: -1 };
  return { text: s.replace(OPEN, '').replace(CLOSE, ''), start, end: end - 1 };
}

function renderType(t: Type, ascii: boolean, mark?: number[]): string {
  const arrow = ascii ? ' -> ' : ' → ', times = ascii ? ' * ' : ' × ';
  const go = (t: Type, prec: number, path: number[]): string => {
    const s = raw(t, prec, path);
    return mark && mark.length === path.length && mark.every((x, i) => x === path[i]) ? OPEN + s + CLOSE : s;
  };
  const raw = (t: Type, prec: number, path: number[]): string => {
    let s: string, p: number;
    switch (t.tag) {
      case 'Arrow': s = go(t.from, 1, [...path, 0]) + arrow + go(t.to, 0, [...path, 1]); p = 0; break;
      case 'Sum': s = go(t.left, 2, [...path, 0]) + ' + ' + go(t.right, 1, [...path, 1]); p = 1; break;
      case 'Prod': s = go(t.left, 3, [...path, 0]) + times + go(t.right, 2, [...path, 1]); p = 2; break;
      case 'TyApp': s = go(t.fn, 3, [...path, 0]) + ' ' + go(t.arg, 4, [...path, 1]); p = 3; break;
      case 'Ref': s = 'Ref ' + go(t.arg, 4, [...path, 0]); p = 3; break;
      case 'Record': return `{${t.fields.map((f, i) => `${f.label}: ${go(f.type, 0, [...path, i])}`).join(', ')}}`;
      case 'Var': case 'Alias': return t.name;
      case 'Kind': return printKind(t.kind, ascii);
      case 'Dyn': return '?';
      // chapter 14: μX. T extends as far right as possible, like ∀
      case 'Mu': s = `${ascii ? 'mu ' : 'μ'}${t.name}. ${go(t.body, 0, [...path, 0])}`; p = 0; break;
      case 'Forall': case 'Exists': case 'TyLam': {
        // ∀X Y. T: consecutive binders are grouped (unless one of them is marked). Like λ, they extend as far right as possible.
        const binders = [t];
        let b = t.body, bpath = [...path, 0];
        while (b.tag === t.tag && !(t.tag === 'Forall' && (t.bound || (b as typeof t).bound)) && !(mark && mark.length === bpath.length && mark.every((x, i) => x === bpath[i]))) { binders.push(b); b = b.body; bpath = [...bpath, 0]; }
        const q = t.tag === 'Forall' ? (ascii ? 'forall ' : '∀') : t.tag === 'Exists' ? (ascii ? 'exists ' : '∃') : (ascii ? '\\' : 'λ');
        const bound = t.tag === 'Forall' && t.bound ? ` <: ${go(t.bound, 0, [...path, -1])}` : '';
        s = `${q}${binderList(binders, ascii)}${bound}. ${go(b, 0, bpath)}`; p = 0; break;
      }
      default: return t.tag;
    }
    return p < prec ? `(${s})` : s;
  };
  return go(t, 0, []);
}

/** The binders of ∀, ∃, λ or Λ: X Y for kind *, F :: * ⇒ * alone, or (F :: * ⇒ *) X in a group. */
function binderList(bs: readonly { name: string; kind?: Kind }[], ascii: boolean): string {
  if (bs.length === 1 && bs[0].kind && bs[0].kind.tag !== 'Star') return `${bs[0].name} :: ${printKind(bs[0].kind, ascii)}`;
  return bs.map((b) => !b.kind || b.kind.tag === 'Star' ? b.name : `(${b.name} :: ${printKind(b.kind, ascii)})`).join(' ');
}

/** Replace each part of T equal to an abbreviation (`type N = …`) by the abbreviation's name. */
export function foldAliases(T: Type, aliases: readonly { name: string; type: Type }[]): Type {
  if (!aliases.length) return T;
  const hit = aliases.find((a) => typeEq(a.type, T));
  if (hit) return { tag: 'Var', name: hit.name };
  switch (T.tag) {
    case 'Arrow': return { tag: 'Arrow', from: foldAliases(T.from, aliases), to: foldAliases(T.to, aliases) };
    case 'Prod': case 'Sum': return { tag: T.tag, left: foldAliases(T.left, aliases), right: foldAliases(T.right, aliases) };
    case 'Forall': case 'Exists': case 'TyLam': return { ...T, ...(T.tag === 'Forall' && T.bound ? { bound: foldAliases(T.bound, aliases) } : {}), body: foldAliases(T.body, aliases.filter((a) => a.name !== T.name)) };
    case 'TyApp': return { tag: 'TyApp', fn: foldAliases(T.fn, aliases), arg: foldAliases(T.arg, aliases) };
    case 'Ref': return { tag: 'Ref', arg: foldAliases(T.arg, aliases) };
    case 'Mu': return { ...T, body: foldAliases(T.body, aliases.filter((a) => a.name !== T.name)) };
    case 'Record': return { tag: 'Record', fields: T.fields.map((f) => ({ label: f.label, type: foldAliases(f.type, aliases) })) };
    default: return T;
  }
}

/**
 * A type read as a proposition: × is ∧, + is ∨, Unit is ⊤, Empty is ⊥, and T → ⊥ is ¬T.
 * Precedence: → (0) < ∨ (1) < ∧ (2) < ¬ and atoms (3).
 */
export function printProp(t: Type): string {
  const go = (t: Type, prec: number): string => {
    let s: string, p: number;
    switch (t.tag) {
      case 'Arrow':
        if (t.to.tag === 'Empty') return '¬' + go(t.from, 3);
        s = go(t.from, 1) + ' → ' + go(t.to, 0); p = 0; break;
      case 'Sum': s = go(t.left, 2) + ' ∨ ' + go(t.right, 1); p = 1; break;
      case 'Prod': s = go(t.left, 3) + ' ∧ ' + go(t.right, 2); p = 2; break;
      case 'Unit': return '⊤';
      case 'Empty': return '⊥';
      case 'Var': return t.name;
      case 'Forall': case 'Exists': {
        const names = [t.name];
        let b = t.body;
        while (b.tag === t.tag) { names.push(b.name); b = b.body; }
        s = `${t.tag === 'Forall' ? '∀' : '∃'}${names.join(' ')}. ${go(b, 0)}`; p = 0; break;
      }
      default: return printType(t);
    }
    return p < prec ? `(${s})` : s;
  };
  return go(t, 0);
}

export interface PrintOptions {
  /** Use `\` and `->` instead of `λ` and `→`, so the output parses back. */
  ascii?: boolean;
  /** A subterm to mark: its position in the output is reported by `printMarked`. */
  mark?: Path;
  /** Several subterms to mark, by their path joined with commas; the value is the mark's id. */
  marks?: ReadonlyMap<string, number>;
  /** Lay the term out on several indented lines, to fit in this many columns. Default: one line. */
  width?: number;
}

const OPEN = '\u0001', CLOSE = '\u0002', MOPEN = '\u0003', MSEP = '\u0004', MCLOSE = '\u0005';

// ---------- Layout (Wadler's "prettier printer") ----------
// A document is text with possible line breaks. A group is printed on one line if it fits in the
// width, else each of its own breaks becomes a newline, indented by the nesting around it.

export type Doc = string | Doc[] | { nest: number; doc: Doc } | { group: Doc } | { br: string };
/** A break: `flat` (a space by default) when its group fits on the line, a newline otherwise. */
export const br = (flat = ' '): Doc => ({ br: flat });
export const nest = (n: number, ...doc: Doc[]): Doc => ({ nest: n, doc });
export const group = (...doc: Doc[]): Doc => ({ group: doc });

/** The width of printed text, not counting the invisible mark characters. */
const visible = (s: string) => s.replace(/[\u0001-\u0005]/g, '').length;

export function layout(doc: Doc, width = Infinity): string {
  type Cmd = [indent: number, flat: boolean, doc: Doc];
  let out = '', col = 0;
  // does the rest of the line (until the first break that will be a newline) fit in w columns?
  const fits = (w: number, cmds: Cmd[], rest: Cmd[]): boolean => {
    const stack = [...cmds];
    let ri = rest.length - 1;
    while (w >= 0) {
      let cmd = stack.pop();
      if (!cmd) { if (ri < 0) return true; cmd = rest[ri--]; }
      const [i, flat, d] = cmd;
      if (typeof d === 'string') w -= visible(d);
      else if (Array.isArray(d)) for (let k = d.length - 1; k >= 0; k--) stack.push([i, flat, d[k]]);
      else if ('nest' in d) stack.push([i + d.nest, flat, d.doc]);
      else if ('group' in d) stack.push([i, flat, d.group]);
      else if (flat) w -= d.br.length;
      else return true;
    }
    return false;
  };
  const stack: Cmd[] = [[0, false, doc]];
  while (stack.length) {
    const [i, flat, d] = stack.pop()!;
    if (typeof d === 'string') { out += d; col += visible(d); }
    else if (Array.isArray(d)) for (let k = d.length - 1; k >= 0; k--) stack.push([i, flat, d[k]]);
    else if ('nest' in d) stack.push([i + d.nest, flat, d.doc]);
    else if ('group' in d) {
      const f = flat || width === Infinity || fits(width - col, [[i, true, d.group]], stack);
      stack.push([i, f, d.group]);
    } else if (flat) { out += d.br; col += d.br.length; }
    else { out = out.replace(/ +$/, '') + '\n' + ' '.repeat(i); col = i; }
  }
  return out;
}

// Precedence: 0 = λ and if (they extend to the right), 1 = application, 2 = atom.
function render(t: Term, opts: PrintOptions): string {
  return layout(renderDoc(t, opts), opts.width);
}

function renderDoc(t: Term, opts: PrintOptions): Doc {
  const lambda = opts.ascii ? '\\' : 'λ';
  const mark = opts.mark;
  const isOne = (path: Path) => !!mark && mark.length === path.length && mark.every((x, i) => x === path[i]);
  const multi = (path: Path) => opts.marks?.get(path.join(','));
  const isMark = (path: Path) => isOne(path) || multi(path) !== undefined;
  const ty = (T: Type) => printType(T, opts.ascii);
  const paren = (cond: boolean, d: Doc): Doc => cond ? ['(', d, ')'] : d;

  const go = (t: Term, prec: number, path: Path): Doc => {
    const s = raw(t, prec, path);
    const id = multi(path);
    const m: Doc = id === undefined ? s : [MOPEN + id + MSEP, s, MCLOSE];
    return isOne(path) ? [OPEN, m, CLOSE] : m;
  };

  const raw = (t: Term, prec: number, path: Path): Doc => {
    switch (t.tag) {
      case 'Var': return t.name;
      case 'True': return 'true';
      case 'False': return 'false';
      case 'Zero': return '0';
      case 'PolyEq': return 'eq';
      case 'Lam': {
        // λx. λy. b is printed λx y. b (unless the inner λ is the marked subterm); a chain of λs stays on one line
        const heads: string[] = [];
        let cur: Term = t, curPath = path;
        for (;;) {
          if (cur.tag !== 'Lam') break;
          if (cur.ann) heads.push(`${lambda}${cur.param}:${ty(cur.ann)}.`);
          else {
            const params = [cur.param];
            let body: Term = cur.body, bodyPath = [...curPath, 0];
            while (body.tag === 'Lam' && !body.ann && !isMark(bodyPath)) { params.push(body.param); body = body.body; bodyPath = [...bodyPath, 0]; }
            heads.push(`${lambda}${params.join(' ')}.`);
            cur = body; curPath = bodyPath;
            if (cur.tag !== 'Lam' || isMark(curPath)) break;
            continue;
          }
          cur = cur.body; curPath = [...curPath, 0];
          if (cur.tag !== 'Lam' || isMark(curPath)) break;
        }
        // the inner λs were printed here, so go() won't see their paths: only chain unmarked ones (checked above)
        return paren(prec > 0, group(heads.join(' '), nest(2, br(), go(cur, 0, curPath))));
      }
      case 'If': {
        // if c then t, on one line if it fits; else on the next line, so that else-if chains line up
        const head = group('if ', go(t.cond, 0, [...path, 0]), nest(2, br(), 'then ', go(t.then, 0, [...path, 1])));
        return paren(prec > 0, group(head, br(), 'else ', go(t.else, 0, [...path, 2])));
      }
      case 'App': return paren(prec > 1, group(go(t.fn, 1, [...path, 0]), nest(2, br(), go(t.arg, 2, [...path, 1]))));
      case 'Unit': return 'unit';
      case 'Pair': return group('(', nest(1, go(t.fst, 0, [...path, 0]), ',', br(), go(t.snd, 0, [...path, 1])), ')');
      case 'Record': return group('{', nest(1, ...t.fields.flatMap((f, i): Doc[] => [i ? [',', br()] : '', `${f.label} = `, go(f.term, 0, [...path, i])])), '}');
      case 'Proj': {
        // (!r).x: without parentheses, !r.x would read the field x of r
        const a = go(t.arg, 2, [...path, 0]);
        return t.arg.tag === 'Deref' ? ['(', a, `).${t.label}`] : [a, `.${t.label}`];
      }
      case 'Fst': case 'Snd': case 'Fix': case 'CallCC': case 'Abort':
        return paren(prec > 1, [`${t.tag.toLowerCase()} `, go(t.arg, 2, [...path, 0])]);
      case 'Inl': case 'Inr': case 'Absurd':
        return paren(prec > 0, [`${t.tag.toLowerCase()} `, go(t.arg, 2, [...path, 0]), t.ann ? ` as ${ty(t.ann)}` : '']);
      case 'Case': {
        // on several lines, as in the editor: the branches under the scrutinee, | in front of the second
        const arrow = opts.ascii ? '=>' : '⇒';
        return paren(prec > 0, group('case ', go(t.scrut, 0, [...path, 0]), ' of',
          nest(4, br(), `inl ${t.lx} ${arrow} `, nest(2, go(t.left, 0, [...path, 1]))),
          nest(2, br(), `| inr ${t.rx} ${arrow} `, nest(4, go(t.right, 0, [...path, 2])))));
      }
      case 'Let':
        return paren(prec > 0, group(`let ${t.name} =`, nest(2, br(), go(t.value, 0, [...path, 0])), ' in', br(), go(t.body, 0, [...path, 1])));
      case 'TAbs': {
        // ΛX. ΛY. t is printed ΛX Y. t
        const params: { name: string; kind?: Kind }[] = [{ name: t.param, kind: t.kind }];
        let body = t.body, bodyPath = [...path, 0];
        while (body.tag === 'TAbs' && !t.bound && !body.bound && !isMark(bodyPath)) { params.push({ name: body.param, kind: body.kind }); body = body.body; bodyPath = [...bodyPath, 0]; }
        const bound = t.bound ? ` <: ${ty(t.bound)}` : '';
        return paren(prec > 0, group(`${opts.ascii ? '/\\' : 'Λ'}${binderList(params, !!opts.ascii)}${bound}.`, nest(2, br(), go(body, 0, bodyPath))));
      }
      case 'Pack':
        return paren(prec > 0, group(`{*${ty(t.witness)},`, nest(2, br(), go(t.arg, 0, [...path, 0])), `} as ${ty(t.ann)}`));
      case 'Unpack':
        return paren(prec > 0, group(`let {${t.tyName}, ${t.name}} =`, nest(2, br(), go(t.value, 0, [...path, 0])), ' in', br(), go(t.body, 0, [...path, 1])));
      case 'TApp': return paren(prec > 1, [go(t.fn, 1, [...path, 0]), ` [${ty(t.arg)}]`]);
      // chapter 13: ascription and references. := and as extend to the right, like λ.
      case 'Ascribe':
        if (t.colon) return ['(', go(t.arg, 0, [...path, 0]), ` : ${ty(t.ann)})`];
        return paren(prec > 0, [go(t.arg, 1, [...path, 0]), ` as ${ty(t.ann)}`]);
      case 'Assign': return paren(prec > 0, group(go(t.target, 1, [...path, 0]), ' :=', nest(2, br(), go(t.value, 0, [...path, 1]))));
      case 'Ref': return paren(prec > 1, ['ref ', go(t.arg, 2, [...path, 0])]);
      case 'Deref': return ['!', go(t.arg, 2, [...path, 0])];
      // chapter 14
      case 'Fold': return paren(prec > 0, ['fold ', go(t.arg, 2, [...path, 0]), ` as ${ty(t.ann)}`]);
      case 'Unfold': return paren(prec > 1, ['unfold ', go(t.arg, 2, [...path, 0])]);
      case 'Loc': return `l${toSub(t.n)}`;
      // chapter 15: casts, inserted by elaboration
      // parenthesized even as the function of an application: ⟨…⟩ f a would read as a cast of f a
      case 'Cast': return paren(prec > 0, [`⟨${ty(t.to)} ⇐ ${ty(t.from)}⟩ `, go(t.arg, 2, [...path, 0])]);
      case 'Blame': return prec > 1 ? `(blame ${t.label})` : `blame ${t.label}`;
      case 'Succ': case 'Pred': case 'IsZero': {
        const n = numeralValue(t);
        if (n !== null) return String(n);
        const kw = t.tag === 'Succ' ? 'succ' : t.tag === 'Pred' ? 'pred' : 'iszero';
        return paren(prec > 1, [`${kw} `, go(t.arg, 2, [...path, 0])]);
      }
    }
  };
  return go(t, 0, []);
}

/**
 * A top-level item of a program, `head` followed by the term (e.g. `let f = `): every line after the first
 * is indented, since a line that starts in the first column begins the next item. A λ indents its body itself.
 */
export function itemDoc(head: string, t: Term, opts: { ascii?: boolean } = {}): Doc {
  const d = renderDoc(t, opts);
  const hangs = t.tag === 'Lam' || t.tag === 'TAbs' || (t.tag === 'Fix' && t.arg.tag === 'Lam');
  return [head, hangs ? d : nest(2, d)];
}

/** The layout document of a term, to be combined with others and printed by `layout`. */
export function termDoc(t: Term, opts: { ascii?: boolean } = {}): Doc {
  return renderDoc(t, opts);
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

/** Chapter 13: a store μ, as l₀ ↦ v₀, l₁ ↦ v₁, … */
export function printStore(store: readonly Term[]): string {
  return store.map((v, i) => `l${toSub(i)} ↦ ${print(v)}`).join(', ');
}

export function printContext(ctx: readonly (readonly [string, Type])[]): string {
  // a type variable bound by Λ (chapter 9) is shown alone, or with its kind if it is not * (chapter 12)
  // chapter 13: a bounded type variable is shown with its bound, X <: T
  return ctx.map(([x, t]) => t.tag === 'Kind' ? (t.bound ? `${x} <: ${printType(t.bound)}` : t.kind.tag === 'Star' ? x : `${x} :: ${printKind(t.kind)}`) : `${x}:${printType(t)}`).join(', ');
}

/** Printed text with nested marked regions (see `printSegments`). */
export type Segment = string | { id: number; parts: Segment[] };

/** Print `t` with each subterm of `paths` marked; mark ids are indices into `paths`. Marks nest. */
export function printSegments(t: Term, paths: Path[], opts: PrintOptions = {}): Segment[] {
  const marks = new Map(paths.map((p, i) => [p.join(','), i]));
  const s = render(t, { ...opts, mark: undefined, marks });
  const root: Segment[] = [];
  const stack: Segment[][] = [root];
  let buf = '';
  const flush = () => { if (buf) stack[stack.length - 1].push(buf); buf = ''; };
  for (let i = 0; i < s.length; i++) {
    const c = s[i];
    if (c === MOPEN) {
      flush();
      const j = s.indexOf(MSEP, i);
      const seg = { id: Number(s.slice(i + 1, j)), parts: [] as Segment[] };
      stack[stack.length - 1].push(seg);
      stack.push(seg.parts);
      i = j;
    } else if (c === MCLOSE) { flush(); stack.pop(); }
    else buf += c;
  }
  flush();
  return root;
}
