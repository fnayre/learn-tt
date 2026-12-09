// Rendering derivation trees: premises above a bar, the conclusion below, the rule's name on the right.

import { print, printContext, printKind, printProp, printType } from '../lib/print';
import type { KDerivation } from '../lib/kinds';
import type { Step } from '../lib/eval';
import { type Term, type Type, subtermAt } from '../lib/syntax';
import type { Ctx, Derivation } from '../lib/typecheck';
import type { SubDerivation } from '../lib/subtype';
import { h } from './dom';

export interface ViewNode {
  conclusion: HTMLElement;
  /** The rule's name; null for an open goal (no bar yet). */
  rule: string | null;
  /** A side condition shown above the bar of a leaf, e.g. "x:Nat ∈ Γ". */
  side?: string;
  premises: ViewNode[];
  state?: 'ok' | 'error' | 'open' | 'selected' | 'blocked';
  message?: string;
  onClick?: () => void;
  /** Hide premises behind a "⋯" (toggled by clicking the conclusion when there's no onClick). */
  collapsed?: boolean;
}

/** Natural deduction names of the typing rules, for reading a derivation as a proof (chapter 6). */
export const LOGIC_RULES: Record<string, string> = {
  'T-Var': 'hyp', 'T-Abs': '→I', 'T-App': '→E', 'T-Pair': '∧I', 'T-Proj1': '∧E₁', 'T-Proj2': '∧E₂',
  'T-Inl': '∨I₁', 'T-Inr': '∨I₂', 'T-Case': '∨E', 'T-Unit': '⊤I', 'T-Absurd': '⊥E', 'T-Let': 'lemma', 'T-CallCC': 'Peirce',
  'T-TAbs': '∀I', 'T-TApp': '∀E', 'T-Pack': '∃I', 'T-Unpack': '∃E',
};

export interface JudgmentOptions {
  showCtx?: boolean;
  /** Show the judgment as a proposition: hypotheses and conclusion in logic notation, without the term. */
  logic?: boolean;
  /** Applied to every type before printing (e.g. to fold type abbreviations). */
  fold?: (T: Type) => Type;
  /** Chapter 15: show t ⇒ T (synthesis) or t ⇐ T (checking) instead of t : T. */
  mode?: '⇒' | '⇐';
}

export function judgment(ctx: Ctx | string, term: Term, type: Type | null | string, opts: JudgmentOptions = {}): HTMLElement {
  if (opts.fold) {
    const f = opts.fold;
    if (typeof ctx !== 'string') ctx = ctx.map(([x, T]) => [x, T.tag === 'Kind' ? T : f(T)] as const);
    if (type && typeof type !== 'string') type = f(type);
  }
  if (typeof ctx === 'string' && opts.logic) ctx = [];
  if (opts.logic) {
    const hyps = (ctx as Ctx).map(([x, T]) => T.tag === 'Kind' ? x : `${x}: ${printProp(T)}`).join(', ');
    const prop = type === null ? '?' : typeof type === 'string' ? type : printProp(type);
    return h('span', { class: 'judgment' },
      ...(opts.showCtx !== false ? [h('span', { class: hyps ? 'j-ctx' : 'j-ctx muted' }, hyps || 'Γ'), ' ', h('span', { class: 'j-turn' }, '⊢'), ' '] : []),
      h('span', { class: type === null ? 'j-type unknown' : 'j-type' }, prop));
  }
  const parts: (Node | string)[] = [];
  if (opts.showCtx !== false) {
    const text = typeof ctx === 'string' ? ctx : printContext(ctx);
    if (text) parts.push(h('span', { class: 'j-ctx' }, text), ' ');
    else parts.push(h('span', { class: 'j-ctx muted' }, 'Γ'), ' ');
    parts.push(h('span', { class: 'j-turn' }, '⊢'), ' ');
  }
  parts.push(h('span', { class: 'j-term' }, print(term)));
  parts.push(h('span', { class: opts.mode ? 'j-mode' : 'j-colon', ...(opts.mode ? { title: opts.mode === '⇒' ? 'synthesis: the type is found' : 'checking: the type is given' } : {}) }, opts.mode ? ` ${opts.mode} ` : ' : '));
  const ty = type === null ? '?' : typeof type === 'string' ? type : printType(type);
  parts.push(h('span', { class: type === null ? 'j-type unknown' : 'j-type' }, ty));
  return h('span', { class: 'judgment' }, ...parts);
}

/** Fold state, kept per node so it survives switching layouts or focusing. */
const folded = new WeakMap<ViewNode, boolean>();
const isFolded = (n: ViewNode) => folded.get(n) ?? !!n.collapsed;
const count = (n: ViewNode): number => 1 + n.premises.reduce((s, p) => s + count(p), 0);
const interactive = (n: ViewNode): boolean => !!n.onClick || n.premises.some(interactive);

type Layout = 'tree' | 'outline';
const LAYOUT_KEY = 'tt-derivation-layout';
let layout: Layout = (() => { try { return localStorage.getItem(LAYOUT_KEY) === 'outline' ? 'outline' : 'tree'; } catch { return 'tree'; } })();

/**
 * Render a derivation. Big static trees get a small bar: switch between the usual tree and an indented
 * outline (which never gets wider than the panel), and focus on a subtree by clicking its rule's name.
 */
export function renderTree(n: ViewNode): HTMLElement {
  if (interactive(n) || count(n) < 8) return renderGentzen(n);
  const view = h('div', { class: 'dt-view' });
  const tools = h('div', { class: 'dt-tools' });
  const body = h('div', { class: 'dt-body' });
  view.append(tools, body);
  let path: ViewNode[] = [n];
  const focus = (m: ViewNode) => { path = [...path, m]; draw(); };
  const draw = () => {
    const top = path[path.length - 1];
    const crumbs = h('span', { class: 'dt-crumbs' });
    path.forEach((m, i) => {
      if (i) crumbs.append(h('span', { class: 'dt-crumb-sep' }, ' › '));
      const label = i === 0 ? 'whole derivation' : m.rule ?? '?';
      if (i === path.length - 1) crumbs.append(h('span', { class: 'dt-crumb here' }, label));
      else {
        const b = h('button', { class: 'dt-crumb', title: 'go back to this judgment' }, label);
        b.addEventListener('click', () => { path = path.slice(0, i + 1); draw(); });
        crumbs.append(b);
      }
    });
    const seg = h('span', { class: 'dt-seg', role: 'group', 'aria-label': 'Layout' });
    for (const [v, label, title] of [['tree', 'Tree', 'premises above the bar, as in the rules'], ['outline', 'Outline', 'each judgment, with its premises indented below it']] as const) {
      const b = h('button', { 'aria-pressed': String(layout === v), title }, label);
      b.addEventListener('click', () => { layout = v; try { localStorage.setItem(LAYOUT_KEY, v); } catch {} draw(); });
      seg.append(b);
    }
    // read the proof from the goal up: fold everything, then reveal one rule per level
    const setAll = (m: ViewNode, f: boolean) => { if (m.premises.length) folded.set(m, f); m.premises.forEach((p) => setAll(p, f)); };
    const frontier = (m: ViewNode): ViewNode[] => !m.premises.length ? [] : isFolded(m) ? [m] : m.premises.flatMap(frontier);
    const edge = frontier(top);
    const btn = (label: string, title: string, act: () => void, disabled = false) => {
      const b = h('button', { title, ...(disabled ? { disabled: '' } : {}) }, label);
      b.addEventListener('click', () => { act(); draw(); });
      return b;
    };
    const steps = h('span', { class: 'dt-seg', role: 'group', 'aria-label': 'Folding' },
      btn('Fold all', 'show only the conclusion', () => setAll(top, true), isFolded(top)),
      btn('Next level ▸', 'reveal the rules one level further up', () => edge.forEach((m) => { folded.set(m, false); m.premises.forEach((p) => p.premises.length && folded.set(p, true)); }), !edge.length),
      btn('Unfold all', 'show the whole derivation', () => setAll(top, false), !edge.length));
    tools.replaceChildren(crumbs, h('span', { class: 'dt-tool-group' }, steps, seg));
    body.replaceChildren(layout === 'tree' ? renderGentzen(top, focus) : renderOutline(top, focus, top !== n));
    view.parentElement?.scrollTo({ left: 0 });
  };
  draw();
  return view;
}

function ruleLabel(n: ViewNode, onFocus: ((n: ViewNode) => void) | undefined, isTop: boolean): HTMLElement {
  if (!onFocus || isTop || !n.premises.length) return h('span', { class: 'dt-rule' }, n.rule ?? '');
  const b = h('button', { class: 'dt-rule focusable', title: 'show only this part of the derivation' }, n.rule ?? '');
  b.addEventListener('click', (e) => { e.stopPropagation(); onFocus(n); });
  return b;
}

/** The usual layout: premises above a bar, the conclusion below, the rule's name on the right. */
function renderGentzen(n: ViewNode, onFocus?: (n: ViewNode) => void, isTop = true): HTMLElement {
  const el = h('div', { class: `dt ${n.state ?? ''}` });
  const prem = h('div', { class: 'dt-prem' });
  const fill = () => {
    prem.replaceChildren();
    if (isFolded(n) && n.premises.length) {
      const k = count(n) - 1;
      const more = h('button', { class: 'dt-more', title: 'unfold: show the premises' }, `⋯ ${k} step${k === 1 ? '' : 's'}`);
      more.addEventListener('click', (e) => { e.stopPropagation(); folded.set(n, false); fill(); });
      prem.append(more);
    }
    else if (n.premises.length) prem.append(...n.premises.map((p) => renderGentzen(p, onFocus, false)));
    else if (n.side) prem.append(h('span', { class: 'dt-side' }, n.side));
  };
  fill();
  if (n.rule !== null) el.append(prem, h('div', { class: 'dt-bar' }), ruleLabel(n, onFocus, isTop));
  const concl = h('div', { class: 'dt-concl' }, n.conclusion);
  if (n.onClick) {
    concl.classList.add('clickable');
    concl.addEventListener('click', (e) => { e.stopPropagation(); n.onClick!(); });
  } else if (n.premises.length) {
    concl.classList.add('toggle');
    concl.title = 'click to fold or unfold the premises';
    concl.addEventListener('click', (e) => { e.stopPropagation(); folded.set(n, !isFolded(n)); fill(); });
  }
  el.append(concl);
  if (n.message) el.append(h('div', { class: 'dt-msg' }, n.message));
  return el;
}

/** The outline layout: each judgment on its own line, its premises indented below it. */
function renderOutline(n: ViewNode, onFocus: (n: ViewNode) => void, isTop = true): HTMLElement {
  const el = h('div', { class: `dto ${n.state ?? ''}` });
  const kids = h('div', { class: 'dto-kids' });
  const tog = h('button', { class: 'dto-tog', 'aria-label': 'fold or unfold the premises' });
  const fill = () => {
    const f = isFolded(n);
    tog.textContent = n.premises.length ? (f ? '▸' : '▾') : '';
    kids.replaceChildren(...(f ? [] : n.premises.map((p) => renderOutline(p, onFocus, false))));
  };
  if (n.premises.length) tog.addEventListener('click', () => { folded.set(n, !isFolded(n)); fill(); });
  else tog.setAttribute('disabled', '');
  fill();
  const row = h('div', { class: 'dto-row' }, tog, h('span', { class: 'dt-concl' }, n.conclusion));
  if (n.rule !== null) row.append(h('span', { class: 'dto-by' }, 'by '), ruleLabel(n, onFocus, isTop));
  if (n.side && !n.rule?.includes(n.side)) row.append(h('span', { class: 'dt-side' }, n.side));
  el.append(row);
  if (n.message) el.append(h('div', { class: 'dt-msg' }, n.message));
  el.append(kids);
  return el;
}

/** A kinding judgment Γ ⊢ T :: K (chapter 12). */
export function kindJudgment(ctx: KDerivation['ctx'], T: Type, K: KDerivation['kind'], showCtx = true): HTMLElement {
  const parts: (Node | string)[] = [];
  if (showCtx) {
    const text = ctx.map(([x, k]) => k.tag === 'Star' ? x : `${x} :: ${printKind(k)}`).join(', ');
    parts.push(h('span', { class: text ? 'j-ctx' : 'j-ctx muted' }, text || 'Γ'), ' ', h('span', { class: 'j-turn' }, '⊢'), ' ');
  }
  parts.push(h('span', { class: 'j-type' }, printType(T)), h('span', { class: 'j-colon' }, ' :: '),
    h('span', { class: K ? 'j-kind' : 'j-kind unknown' }, K ? printKind(K) : '?'));
  return h('span', { class: 'judgment' }, ...parts);
}

/** A kinding derivation as a view tree. */
export function kindingView(d: KDerivation, collapsed = false, showCtx = true): ViewNode {
  return {
    conclusion: kindJudgment(d.ctx, d.type, d.kind, showCtx),
    rule: d.rule,
    side: d.side,
    premises: d.premises.map((p) => kindingView(p, false, showCtx)),
    state: d.error ? 'error' : d.kind ? 'ok' : 'blocked',
    message: d.error,
    collapsed: collapsed && !hasKindError(d),
  };
}
const hasKindError = (d: KDerivation): boolean => !!d.error || d.premises.some(hasKindError);

/** A subtyping judgment Γ ⊢ S <: T (chapter 13). */
export function subJudgment(d: SubDerivation, showCtx = true, fold?: (T: Type) => Type): HTMLElement {
  const f = fold ?? ((T: Type) => T);
  const parts: (Node | string)[] = [];
  if (showCtx && !d.rel) {
    const text = printContext(d.ctx.filter(([, T]) => T.tag === 'Kind'));
    parts.push(h('span', { class: text ? 'j-ctx' : 'j-ctx muted' }, text || 'Γ'), ' ', h('span', { class: 'j-turn' }, '⊢'), ' ');
  }
  parts.push(h('span', { class: 'j-type' }, printType(f(d.sub))), h('span', { class: 'j-turn' }, d.rel ? ` ${d.rel} ` : ' <: '), h('span', { class: 'j-type' }, printType(f(d.sup))));
  return h('span', { class: 'judgment' }, ...parts);
}

/** A subtyping derivation as a view tree. */
export function subView(d: SubDerivation, collapsed = false, showCtx = true, fold?: (T: Type) => Type, foldBelow?: number, depth = 0): ViewNode {
  return {
    conclusion: subJudgment(d, showCtx, fold),
    rule: d.rule,
    side: d.side,
    premises: d.premises.map((p) => subView(p, false, showCtx, fold, foldBelow, depth + 1)),
    state: d.ok === true ? 'ok' : d.error ? 'error' : 'blocked',
    message: d.error,
    collapsed: (collapsed && d.ok === true) || (foldBelow !== undefined && depth >= foldBelow && d.premises.length > 0),
  };
}

/** A typing derivation as a view tree. `foldBelow`: collapse nodes deeper than this. */
export function derivationView(d: Derivation, opts: JudgmentOptions & { foldBelow?: number } = {}, depth = 0): ViewNode {
  // Fω: the kinding premises (folded), and the type equivalences the rule relied on, as the checker saw them
  const extra: ViewNode[] = [
    ...(d.kinding ?? []).map((k) => kindingView(k, true, opts.showCtx !== false)),
    ...(d.conv ?? []).map(([S, T]): ViewNode => ({
      conclusion: h('span', { class: 'judgment' }, h('span', { class: 'j-type' }, printType(S)), h('span', { class: 'j-turn' }, ' ≡ '), h('span', { class: 'j-type' }, printType(T))),
      rule: '≡', side: 'same normal form', premises: [], state: 'ok',
    })),
    // chapter 13: the subtyping premises (folded unless they fail)
    ...(d.subs ?? []).map((s) => subView(s, true, opts.showCtx !== false, opts.fold)),
  ];
  return {
    conclusion: judgment(d.ctxText ?? d.ctx, d.term, d.mode === '⇐' ? d.goal ?? d.type : d.type, { ...opts, mode: d.mode }),
    // chapter 15: Sub⇐ says which comparison it made, even with a premise above it
    rule: opts.logic ? LOGIC_RULES[d.rule] ?? d.rule : d.mode && d.side && d.premises.length ? `${d.rule}  ${d.side}` : d.rule,
    side: opts.logic && d.rule === 'T-Var' && d.term.tag === 'Var' ? d.term.name : d.side,
    premises: [...d.premises.map((p) => derivationView(p, opts, depth + 1)), ...extra],
    state: d.error ? 'error' : d.type ? 'ok' : 'blocked',
    message: d.error,
    collapsed: opts.foldBelow !== undefined && depth >= opts.foldBelow && !hasError(d),
  };
}

function hasError(d: Derivation): boolean {
  return !!d.error || d.premises.some(hasError) || (d.kinding ?? []).some(hasKindError) || (d.subs ?? []).some((s) => s.ok !== true);
}

/** The derivation of one evaluation step: a congruence rule per level, the computation rule on top. */
export function stepView(s: Step): ViewNode {
  let node: ViewNode | null = null;
  for (let k = s.path.length; k >= 0; k--) {
    const prefix = s.path.slice(0, k);
    const before = subtermAt(s.before, prefix), after = subtermAt(s.after, prefix);
    const concl = h('span', { class: 'judgment' },
      h('span', { class: 'j-term' }, print(before)), h('span', { class: 'j-turn' }, '  ⟶  '), h('span', { class: 'j-term' }, print(after)));
    node = {
      conclusion: concl,
      rule: s.rules[k],
      side: k === s.path.length && s.unfolded ? `${s.unfolded} is defined above` : undefined,
      premises: node ? [node] : [],
      state: 'ok',
    };
  }
  return node!;
}
