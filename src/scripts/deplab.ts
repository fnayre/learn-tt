// The Lab for the dependently typed languages (chapter 16 on): an editor, the types of the
// program's items, their derivations, the places where the checker compared types by computing
// them (the conversion rule), and the program's result computed step by step.

import { DEP_EXAMPLES, depExampleById, type DepExample } from '../lib/examples';
import {
  type Conv, type Corner, type Ctx, type DDeriv, type DItem, type DProgram, type DStep, type DTerm, type PiResult, CCW, CORNERS, LF, LP, PI_KEYWORDS, STAR, checkPi,
  NormalizeError, alphaEq, cornerByName, defsOf, firstError, fold, fresh, freeVars, itemError, normalize, printCtx, printD, printMarked, printPiChain, runMain, stuckAt,
  trace, tryParsePi, whnf,
} from '../lib/pi';
import type { Meta } from '../lib/elab';
import { canonicalForms } from '../lib/lf';
import { type EqNode, type Value, Evaluator, eqNodes, printValue, readBack, vvar } from '../lib/nbe';
import { fitChains, h } from './dom';
import { type Annotation, createEditor } from './editor';
import { type ViewNode, renderTree } from './tree';

type Tab = 'types' | 'tree' | 'conv' | 'run' | 'cube' | 'canon' | 'eq' | 'nbe' | 'goals' | 'elab';
const TAB_NAMES: Record<Tab, string> = { types: 'Types', tree: 'Derivation', conv: 'Conversion', run: 'Run', cube: 'Cube', canon: 'Canonical forms', eq: 'Equality', nbe: 'NbE', goals: 'Goals', elab: 'Elaborate' };
const ALL_CORNERS = [...CORNERS, STAR];
/** The systems of the corner menu: the cube, λ*, LF (chapter 18), and CCω, with universes (chapter 22). */
const MENU_CORNERS = [...ALL_CORNERS, LF, CCW];
const SIZES = [2, 3, 4, 5, 6, 8, 10, 12, 16, 20, 25, 30, 40, 60];
const cornerOf = (e: DepExample) => cornerByName(e.corner ?? 'λP') ?? LP;
const TYPE_WORDS = new Set(['Type', 'Nat', 'Bool', 'Unit', 'Empty']);
const SPEC = { keywords: PI_KEYWORDS, isType: (w: string) => TYPE_WORDS.has(w) || /^[A-Z]/.test(w) };
const SHOWN_STEPS = 400;

/** A term, with the subterm at `mark` highlighted. */
function markedTerm(t: DTerm, mark: string[] | null, cls = 'redex', tag: 'div' | 'code' = 'div'): HTMLElement {
  if (!mark) return h(tag, { class: tag === 'div' ? 'term' : '' }, printD(t));
  const m = printMarked(t, mark);
  if (m.start < 0) return h(tag, { class: tag === 'div' ? 'term' : '' }, m.text);
  return h(tag, { class: tag === 'div' ? 'term' : '' }, m.text.slice(0, m.start), h('span', { class: cls }, m.text.slice(m.start, m.end)), m.text.slice(m.end));
}

class DepLab extends HTMLElement {
  private tabs: Tab[] = [];
  private tab: Tab = 'types';
  private examples: DepExample[] = [];
  private editor!: ReturnType<typeof createEditor>;
  private program: DProgram | null = null;
  private res: PiResult | null = null;
  private treeItem = -1;
  private convPick = -1;
  private eqPick = -1;
  private maxSize = 6;
  private corner: Corner = LP;
  private cornerSelect: HTMLSelectElement | null = null;
  private timer: number | undefined;
  private tabBar!: HTMLElement;
  private controls!: HTMLElement;
  private panel!: HTMLElement;

  connectedCallback() {
    if (this.editor) return;
    this.tabs = (this.dataset.tabs?.split(',') as Tab[] | undefined) ?? ['types', 'tree', 'conv', 'run'];
    this.tab = (this.dataset.tab as Tab) ?? this.tabs[0];
    if (this.dataset.size) this.maxSize = Number(this.dataset.size);
    const ids = this.dataset.examples?.split(',') ?? (this.dataset.example ? [this.dataset.example] : undefined);
    this.examples = ids ? ids.map((id) => depExampleById(id)!).filter(Boolean) : DEP_EXAMPLES;
    const first = depExampleById(this.dataset.example ?? '') ?? this.examples[0];

    const select = h('select', { 'aria-label': 'Example' });
    for (const e of this.examples) select.append(h('option', { value: e.id }, e.title));
    if (this.examples.length < 2) select.hidden = true;
    select.value = first.id;
    this.corner = cornerOf(first);
    select.addEventListener('change', () => {
      const e = depExampleById(select.value)!;
      this.corner = cornerOf(e);
      if (this.cornerSelect) this.cornerSelect.value = this.corner.name;
      this.editor.setDoc(e.source);
      this.treeItem = -1;
      this.analyze();
    });

    // the corner of the λ-cube to check in (chapter 17 on)
    const toolbar = h('div', { class: 'toolbar' }, select);
    if (this.dataset.corners !== undefined || this.tabs.includes('cube') || this.examples.some((e) => e.corner)) {
      const cs = h('select', { 'aria-label': 'Corner of the λ-cube' }) as HTMLSelectElement;
      for (const c of MENU_CORNERS) cs.append(h('option', { value: c.name }, c.typeInType ? `${c.name} (Type : Type)` : c.name));
      cs.value = this.corner.name;
      cs.addEventListener('change', () => this.setCorner(cornerByName(cs.value)!));
      this.cornerSelect = cs;
      toolbar.append(h('label', { class: 'corner-pick' }, 'Check in ', cs));
    }

    this.tabBar = h('div', { class: 'tabs', role: 'tablist' });
    for (const t of this.tabs) {
      const b = h('button', { role: 'tab', 'aria-selected': String(t === this.tab) }, TAB_NAMES[t]);
      b.addEventListener('click', () => { this.tab = t; this.render(); });
      this.tabBar.append(b);
    }
    if (this.tabs.length < 2) this.tabBar.hidden = true;
    const editorBox = h('div', { class: 'editor' });
    this.controls = h('div', { class: 'controls' });
    this.panel = h('div', { class: 'panel' });
    // long Π types go one binder per line when they do not fit the panel's width
    let width = -1;
    new ResizeObserver(([e]) => {
      if (e.contentRect.width === width) return;
      width = e.contentRect.width;
      fitChains(this.panel);
    }).observe(this.panel);
    toolbar.append(this.tabBar);
    this.replaceChildren(toolbar, editorBox, this.controls, this.panel);
    this.editor = createEditor(editorBox, first.source, () => {
      clearTimeout(this.timer);
      this.timer = window.setTimeout(() => this.analyze(), 350);
    }, { spec: SPEC });
    this.analyze();
  }

  private setCorner(c: Corner) {
    this.corner = c;
    if (this.cornerSelect) this.cornerSelect.value = c.name;
    this.analyze();
  }

  /** Print a type with the program's definitions folded back in. */
  /** Implicit arguments are left out, as the program wrote them (chapter 22); the Elaborate tab shows them. */
  private show = (t: DTerm) => printD(this.res ? fold(t, this.res.patterns) : t, { implicits: false });

  /** A type as a code element: an arrow chain is split by binder, so that fitChains can put a long one on several lines. */
  private typeCode(T: DTerm): HTMLElement {
    const parts = printPiChain(this.res ? fold(T, this.res.patterns) : T, { implicits: false });
    if (parts.length < 2) return h('code', { class: 'j-type' }, parts[0]);
    const code = h('code', { class: 'j-type pi-chain' });
    parts.forEach((p, i) => {
      if (i) code.append(' ');
      code.append(h('span', { class: 'pi-part' }, ...(i ? [h('span', { class: 'pi-arrow' }, '→ ')] : []), p));
    });
    return code;
  }

  private analyze() {
    const parsed = tryParsePi(this.editor.getDoc());
    this.convPick = -1;
    this.eqPick = -1;
    if (!parsed.ok) {
      this.program = null;
      this.res = null;
      this.editor.decorate(new Map([[parsed.error.line, { text: parsed.error.message, cls: 'bad' }]]), new Map([[parsed.error.line, 'cm-line-error']]));
    } else {
      this.program = parsed.program;
      this.res = checkPi(parsed.program, this.corner);
      const ann = new Map<number, Annotation>(), lines = new Map<number, string>();
      for (const it of this.res.items) {
        // a data declaration: its constructors on their own lines (chapter 20)
        const badCon = it.cons?.find((c) => !c.type);
        for (const c of it.cons ?? []) {
          if (c.line === it.line) continue;
          if (c.type) ann.set(c.line, { text: `${c.name} : ${this.show(c.type)}`, cls: 'good' });
          else {
            ann.set(c.line, { text: firstError(c.formation)?.error ?? 'type error', cls: 'bad' });
            lines.set(c.line, 'cm-line-error');
          }
        }
        const filled = it.solvedGoals?.length ? `  · filled in by unification: ${it.solvedGoals.map((g) => g.name).join(' ')}` : '';
        const open = (it.goals?.length ? `  · ${it.goals.length} open goal${it.goals.length === 1 ? '' : 's'}: ${it.goals.map((g) => g.name).join(' ')}` : '') + filled;
        if (it.type) ann.set(it.line, { text: `${it.name ? it.name + ' ' : ''}: ${this.show(it.type)}${open}`, cls: 'good' });
        else if (badCon && badCon.line !== it.line && !firstError(it.formation)) ann.set(it.line, { text: `${it.name} is rejected: see ${badCon.name}`, cls: 'bad' });
        else {
          ann.set(it.line, { text: itemError(it)?.error ?? 'type error', cls: 'bad' });
          lines.set(it.line, 'cm-line-error');
        }
      }
      this.editor.decorate(ann, lines);
      if (this.treeItem >= this.res.items.length) this.treeItem = -1;
    }
    this.render();
  }

  private render() {
    for (const [i, b] of [...this.tabBar.children].entries()) b.setAttribute('aria-selected', String(this.tabs[i] === this.tab));
    this.controls.replaceChildren();
    this.panel.replaceChildren();
    if (!this.program || !this.res) {
      this.panel.append(h('p', { class: 'status bad' }, 'Syntax error'), h('p', { class: 'hint' }, 'Fix the highlighted line to continue.'));
      return;
    }
    switch (this.tab) {
      case 'types': return this.renderTypes();
      case 'tree': return this.renderTree();
      case 'conv': return this.renderConv();
      case 'run': return this.renderRun();
      case 'cube': return this.renderCube();
      case 'canon': return this.renderCanon();
      case 'eq': return this.renderEq();
      case 'nbe': return this.renderNbe();
      case 'goals': return this.renderGoals();
      case 'elab': return this.renderElab();
    }
  }

  /** The normal form of a type, with the definitions folded back, when it differs from the type as written. */
  private computed(T: DTerm): DTerm | null {
    try {
      const n = normalize(T, defsOf(this.res!.ctx));
      return this.show(n) === this.show(T) ? null : n;
    } catch { return null; }
  }

  // ---------- Types ----------

  private renderTypes() {
    const res = this.res!;
    const ok = res.items.every((it) => it.type);
    const where = this.cornerSelect ? ` in ${this.corner.name}` : '';
    const goals = res.items.reduce((n, it) => n + (it.goals?.length ?? 0), 0);
    const open = goals ? `, with ${goals} open goal${goals === 1 ? '' : 's'}` : '';
    this.panel.append(h('p', { class: `status ${ok ? 'good' : 'bad'}` }, ok ? `Well typed${where}${open}` : `Ill typed${where}`));
    const list = h('ul', { class: 'types-list' });
    for (const [i, it] of res.items.entries()) {
      const li = h('li', {}, h('span', { class: 'ln' }, `line ${it.line}`), ' ', h('strong', {}, it.name ?? 'the result'), ' ');
      if (it.type) {
        li.append(h('span', { class: 'j-colon' }, ': '), this.typeCode(it.type));
        const c = this.computed(it.type);
        if (c) li.append(h('span', { class: 'muted' }, ', which computes to '), this.typeCode(c));
        if (it.goals?.length) li.append(h('span', { class: 'muted' }, ` (incomplete: ${it.goals.map((g) => g.name).join(', ')} still to fill in)`));
        if (it.kind === 'postulate') li.append(h('span', { class: 'muted' }, ' (postulated)'));
        else if (it.type.tag === 'Sort' || (it.type.tag === 'Pi' && finalSort(it.type))) li.append(h('span', { class: 'muted' }, ` (${whatReturnsType(it.type)})`));
      } else {
        const badCon = !firstError(it.formation) && it.cons?.find((c) => !c.type);
        li.append(h('span', { class: 'bad' }, badCon ? `rejected, because of its constructor ${badCon.name}` : itemError(it)?.error ?? 'type error'));
      }
      if (this.tabs.includes('tree') && (it.derivation || it.formation)) {
        const b = h('button', { class: 'linkish' }, 'derivation');
        b.addEventListener('click', () => { this.treeItem = i; this.tab = 'tree'; this.render(); });
        li.append(' ', b);
      }
      if (it.kind === 'data') li.append(this.dataTypes(it));
      list.append(li);
    }
    this.panel.append(list);
    fitChains(list);
  }

  /** The constants a data declaration declares: its constructors, and its eliminator (chapter 20). */
  private dataTypes(it: DItem): HTMLElement {
    const sub = h('ul', { class: 'types-list data-consts' });
    for (const c of it.cons ?? []) {
      sub.append(h('li', {}, h('span', { class: 'muted' }, 'constructor '), h('strong', {}, c.name), ' ',
        c.type ? h('span', {}, h('span', { class: 'j-colon' }, ': '), this.typeCode(c.type)) : h('span', { class: 'bad' }, firstError(c.formation)?.error ?? 'type error')));
    }
    if (it.elim) {
      sub.append(h('li', {}, h('span', { class: 'muted' }, 'eliminator '), h('strong', {}, it.elim.name), ' ',
        h('span', { class: 'j-colon' }, ': '), this.typeCode(it.elim.type),
        h('span', { class: 'muted' }, this.corner.universes ? ' (its motive returns types of the next universe: by cumulativity, it may also return values, or types of a smaller universe)' : ' (its motive may also return types, with Kind in place of the last Type: large elimination)')));
    } else if (it.cons) {
      sub.append(h('li', { class: 'muted' }, 'no eliminator: the declaration is rejected'));
    }
    return sub;
  }

  // ---------- Derivation ----------

  private judgment(d: DDeriv, type: DTerm | null): HTMLElement {
    const ctx = printCtx(d.ctx, this.show);
    // chapter 22: the mode of each judgment, ⇒ synthesized and ⇐ checked
    const colon = this.dataset.modes !== undefined && d.mode ? (d.mode === 'synth' ? ' ⇒ ' : ' ⇐ ') : ' : ';
    return h('span', { class: 'judgment' },
      h('span', { class: ctx ? 'j-ctx' : 'j-ctx muted' }, ctx || 'Γ'), ' ', h('span', { class: 'j-turn' }, '⊢'), ' ',
      h('span', { class: 'j-term' }, printD(d.term)), h('span', { class: 'j-colon' }, colon),
      h('span', { class: type ? 'j-type' : 'j-type unknown' }, type ? this.show(type) : '?'));
  }

  private view(d: DDeriv, depth = 0): ViewNode {
    const extra: ViewNode[] = [];
    if (d.conv) {
      const c = d.conv;
      const nf = c.nfFound && c.ok ? printD(c.nfFound) : null;
      extra.push({
        conclusion: h('span', { class: 'judgment' }, h('span', { class: 'j-type' }, this.show(c.found)), h('span', { class: 'j-turn' }, c.ok ? ' ≡ ' : ' ≢ '),
          h('span', { class: 'j-type' }, c.shape ? printD(c.expected) : this.show(c.expected))),
        rule: '≡',
        side: c.shape ? 'compute the outermost constructor' : c.ok && !sameNf(c) ? 'equal up to η' : nf ? `both compute to ${nf.length > 80 ? nf.slice(0, 77) + '…' : nf}` : c.ok ? 'same normal form' : 'different normal forms',
        premises: [], state: c.ok ? 'ok' : 'error',
      });
    }
    return {
      conclusion: this.judgment(d, d.type ?? null),
      // T-Conv's comparison is shown by its ≡ premise
      rule: d.side && d.premises.length && !d.conv ? `${d.rule}  ${d.side}` : d.rule,
      side: d.premises.length ? undefined : d.side,
      premises: [...d.premises.map((p) => this.view(p, depth + 1)), ...extra],
      state: d.error ? 'error' : d.type ? 'ok' : 'blocked',
      message: d.error || undefined,
      collapsed: depth >= 6 && !firstError(d),
    };
  }

  private renderTree() {
    const items = this.res!.items;
    const idx = this.treeItem >= 0 ? this.treeItem : items.length - 1;
    if (items.length > 1) {
      const sel = h('select', { 'aria-label': 'Which item' });
      for (const [i, it] of items.entries()) sel.append(h('option', { value: String(i) }, it.name ?? 'the result'));
      sel.value = String(idx);
      sel.addEventListener('change', () => { this.treeItem = Number(sel.value); this.render(); });
      this.controls.append(h('label', {}, 'Derivation of ', sel));
    }
    const it = items[idx];
    if (it.formation) {
      const bad = !!firstError(it.formation);
      const box = h('details', { class: 'why', ...(bad || (!it.derivation && !it.cons) ? { open: '' } : {}) },
        h('summary', {}, it.kind === 'postulate' || it.kind === 'data' ? 'Its type is well formed' : 'Its declared type is well formed'),
        h('div', { class: 'dt-scroll' }, renderTree(this.view(it.formation))));
      this.panel.append(box);
    }
    for (const c of it.cons ?? []) {
      const bad = !!firstError(c.formation);
      this.panel.append(h('details', { class: 'why', ...(bad ? { open: '' } : {}) },
        h('summary', {}, `The type of the constructor ${c.name} is well formed${bad ? ' (it is not)' : ''}`),
        h('div', { class: 'dt-scroll' }, renderTree(this.view(c.formation)))));
    }
    if (it.derivation) this.panel.append(h('div', { class: 'dt-scroll' }, renderTree(this.view(it.derivation))));
    const modes = this.dataset.modes !== undefined ? 'Each judgment has a mode: Γ ⊢ t ⇒ T, the checker synthesized T; Γ ⊢ t ⇐ T, T was known, and t was checked against it. T-Hole and T-Goal turn a _ or a ? into an unknown, ?1 or ?name, shown here with what unification found for it; T-Implicit is an implicit argument the checker inserted. ' : '';
    this.panel.append(h('p', { class: 'hint' }, modes + 'Γ lists the variables bound by λ and by natrec; definitions and postulates are part of the context too, but are not shown. T-Conv marks each place where a term is used at a type written differently from its own: the premise ≡ says the two types compute to the same normal form. With T-App, the side [x := u] is the substitution in the result type.' + (this.cornerSelect ? ' With T-Pi, the side (s₁, s₂) names the rule used: the sort of the domain, and the sort of the body.' : '') + ' Click a judgment to fold it.'));
  }

  // ---------- Conversion ----------

  private renderConv() {
    const res = this.res!;
    const convs = res.convs;
    if (!convs.length) {
      this.panel.append(h('p', { class: 'hint' }, 'The checker never had to compute: every type it compared was written the same way.'));
      return;
    }
    this.panel.append(h('p', { class: 'hint' }, `The checker computed ${convs.length} time${convs.length === 1 ? '' : 's'}: wherever a type was written differently from the type needed, or wasn't visibly a function or pair type. Click one to see both sides computed, step by step.`));
    const list = h('ol', { class: 'eqs origins' });
    for (const [i, c] of convs.entries()) {
      const item = res.items[c.item ?? 0];
      const li = h('li', { class: i === this.convPick ? 'picked' : '' },
        h('span', { class: c.ok ? 'good' : 'bad' }, c.ok ? '✓ ' : '✗ '),
        h('code', {}, this.show(c.found)), c.ok ? ' ≡ ' : ' ≢ ', h('code', {}, c.shape ? printD(c.expected) : this.show(c.expected)),
        h('span', { class: 'muted small' }, `  the type of ${clip(printD(c.term))}${item?.name ? `, in ${item.name}` : ''}`));
      li.addEventListener('click', () => { this.convPick = i === this.convPick ? -1 : i; this.render(); });
      list.append(li);
      if (i === this.convPick) list.append(this.convDetail(c));
    }
    this.panel.append(list);
  }

  private convDetail(c: Conv): HTMLElement {
    const box = h('li', { class: 'conv-detail' });
    const defs = defsOf(c.ctx);
    const ctx = printCtx(c.ctx, this.show);
    if (ctx) box.append(h('p', { class: 'hint' }, `In the context ${ctx}, where the variables are unknown: computation stops at them.`));
    const side = (label: string, T: DTerm, toWhnf: boolean) => {
      const tr = trace(T, defs, 500);
      // for the outermost constructor only, stop at the first step whose result has it
      let steps = tr.steps;
      if (toWhnf) {
        const k = steps.findIndex((s) => s.after.tag === c.expected.tag);
        if (k >= 0) steps = steps.slice(0, k + 1);
      }
      box.append(h('p', { class: 'termhead' }, label, ' ', h('code', {}, this.show(T)), steps.length ? ` (${steps.length} step${steps.length === 1 ? '' : 's'})` : ' (already a normal form)'));
      if (steps.length) box.append(this.stepList(T, steps, toWhnf ? false : tr.done));
    };
    side(c.shape ? 'The type' : 'Found', c.found, !!c.shape);
    if (!c.shape) side('Needed', c.expected, false);
    if (c.cumulative) {
      box.append(h('p', { class: 'good' }, 'A smaller universe fits in a larger one (cumulativity, chapter 22): a type of Typeᵢ is also a type of Typeⱼ for j ≥ i. T-Conv applies.'));
    } else if (c.unify) {
      box.append(h('p', { class: c.ok ? 'good' : 'bad' }, c.ok
        ? `Both sides had unknowns, so the checker compared them by unification (chapter 22)${c.unify === 'postponed' ? ', after putting the equation aside until more unknowns were solved' : ''}. With the solutions filled in, as shown here, they are equal.`
        : 'Unification found two different heads: no solution of the unknowns makes these types equal.'));
    } else if (!c.shape) {
      box.append(h('p', { class: c.ok ? 'good' : 'bad' }, c.ok && !sameNf(c)
        ? 'Different normal forms, but equal up to η (chapter 19): one is a λ or a pair, and the other is not, but they agree on every argument, or on both projections. T-Conv applies.'
        : c.ok
        ? 'Same normal form (up to the names of bound variables): the types are equal, and T-Conv applies.'
        : 'Different normal forms: the types are not equal, so the term is rejected.'));
    } else {
      box.append(h('p', { class: 'hint' }, `The checker only needed to see that the type is ${c.shape}, so it computed until the outermost constructor appeared (its weak head normal form).`));
    }
    return box;
  }

  private stepList(start: DTerm, steps: DStep[], done: boolean): HTMLElement {
    const list = h('ol', { class: 'trace tysteps', start: '0' });
    const shown = steps.slice(0, SHOWN_STEPS);
    list.append(h('li', {}, h('span', { class: 'arrow' }, ' '), markedTerm(start, steps[0]?.path ?? null, 'redex', 'code')));
    for (const [k, s] of shown.entries()) {
      list.append(h('li', {}, h('span', { class: 'arrow' }, '⟶'), markedTerm(s.after, steps[k + 1]?.path ?? null, 'redex', 'code'),
        h('span', { class: 'rulechain' }, s.unfolded ? `δ ${s.unfolded}` : s.rule)));
    }
    if (steps.length > shown.length) list.append(h('li', { class: 'muted' }, `… ${steps.length - shown.length} more steps`));
    if (!done && steps.length >= 500) list.append(h('li', { class: 'muted' }, '… (stopped)'));
    return list;
  }

  // ---------- Run ----------

  private renderRun() {
    const r = runMain(this.program!, this.res!);
    if (!r) {
      this.panel.append(h('p', { class: 'hint' }, 'Nothing to run: end the program with an expression (a line that is not a definition).'));
      return;
    }
    if (this.res!.items.some((it) => !it.type)) this.panel.append(h('p', { class: 'hint warn-note' }, '⚠ The type checker rejects this program. Computation ignores types, so you can run it anyway.'));
    const mi = this.program!.items.findIndex((i) => i.kind === 'main');
    const main = this.res!.items[mi]?.elab ?? this.program!.items[mi].term!;
    const stuck = r.done ? stuckAt(r.final) : null;
    this.panel.append(markedTerm(r.final, stuck, 'stuck'));
    const p = h('p', { class: `status ${r.done && !stuck ? 'good' : 'bad'}` });
    if (!r.done) p.append('No result yet: the evaluator gave up after ', String(r.steps.length), ' steps.');
    else if (stuck) p.append('Stuck: no rule applies, but this is not a value. The highlighted part is what the type checker rejected.');
    else p.append(`Result, in ${r.steps.length} step${r.steps.length === 1 ? '' : 's'}`);
    const mainType = this.res!.items.find((i) => i.kind === 'main')?.type;
    if (mainType && r.done && !stuck) p.append(h('span', { class: 'muted' }, ` (of type ${this.show(mainType)})`));
    this.panel.append(p);
    this.panel.append(h('details', { class: 'trace-box', ...(r.steps.length <= 40 ? { open: '' } : {}) },
      h('summary', {}, `Trace (${r.steps.length} step${r.steps.length === 1 ? '' : 's'})`), this.stepList(main, r.steps, r.done)));
    this.panel.append(h('p', { class: 'hint' }, 'Normal order: the leftmost, outermost redex first, inside λs too. δ unfolds a definition, β applies a λ, and E-NatRecS turns natrec (succ k) into the succ case, with r bound to the recursion on k.' + (this.program!.items.some((i) => i.kind === 'data') ? ' ι applies an eliminator to a constructor: it takes that constructor\'s case, with the eliminator applied again to each recursive field.' : '')));
  }
  // ---------- Goals (chapter 22) ----------

  /** A type as the checker sees it after computing: its weak head normal form, then its normal form, with the definitions folded back; null when it is already that. */
  private goalComputed(T: DTerm, ctx: Ctx): DTerm | null {
    try {
      const defs = defsOf(ctx);
      const n = normalize(whnf(T, defs), defs, new Set(ctx.filter((e) => e.kind === 'var').map((e) => e.name)));
      return this.show(n) === this.show(T) ? null : n;
    } catch { return null; }
  }

  private renderGoals() {
    const res = this.res!;
    const withGoals = res.items.filter((it) => it.goals?.length);
    const solved = res.items.flatMap((it) => (it.solvedGoals ?? []).map((g) => ({ it, g })));
    const n = withGoals.reduce((k, it) => k + it.goals!.length, 0);
    if (!withGoals.length) {
      const bad = res.items.some((it) => !it.type);
      this.panel.append(h('p', { class: `status ${bad ? 'bad' : 'good'}` }, bad ? 'No open goals, but the program has a type error' : 'No open goals: the proof is complete'));
      if (!solved.length) this.panel.append(h('p', { class: 'hint' }, 'Write ? (or ?name) where a term is still to come: the checker accepts the rest, and lists here what each hole needs.'));
    } else this.panel.append(h('p', { class: 'status' }, `${n} open goal${n === 1 ? '' : 's'}${solved.length ? `, and ${solved.length} filled in by unification` : ''}`));
    // goals that the rest of the program determined: unification filled them in, so there is nothing left to choose
    const solvedBoxes = solved.map(({ it, g }) => (h('div', { class: 'goal solved' },
        h('p', { class: 'termhead' }, h('strong', {}, g.name), h('span', { class: 'muted' }, `  in ${it.name ?? 'the result'}, line ${it.line}: filled in by unification`)),
        h('p', { class: 'goal-type' }, h('code', {}, `${g.name} := ${this.show(g.solution)}`), h('span', { class: 'muted' }, ' : '), this.typeCode(g.type)),
        h('p', { class: 'muted small' }, `Not an open goal: the types around it leave only one possible term. Write ${this.show(g.solution)} there, or _ to let the checker fill it in.`))));
    if (!withGoals.length) { this.panel.append(...solvedBoxes); return; }
    for (const it of withGoals) {
      for (const g of it.goals!) {
        const box = h('div', { class: 'goal' });
        box.append(h('p', { class: 'termhead' }, h('strong', {}, g.name), h('span', { class: 'muted' }, `  in ${it.name ?? 'the result'}, line ${it.line}`)));
        const vars = g.ctx.filter((e) => e.kind === 'var');
        const list = h('ul', { class: 'types-list goal-ctx' });
        // the context's types as the checker sees them, computed (r : P k is shown as what P k computes to)
        for (const e of vars) list.append(h('li', {}, h('strong', {}, e.name), h('span', { class: 'j-colon' }, ' : '), this.typeCode(this.goalComputed(e.type, g.ctx) ?? e.type)));
        if (vars.length) box.append(list);
        else box.append(h('p', { class: 'muted small' }, 'No variables in scope (the definitions above can be used).'));
        box.append(h('hr', { class: 'goal-line' }));
        const goal = h('p', { class: 'goal-type' }, h('span', { class: 'muted' }, 'Goal: '), this.typeCode(g.type));
        const c = this.goalComputed(g.type, g.ctx);
        if (c) goal.append(h('span', { class: 'muted' }, ', which computes to '), this.typeCode(c));
        box.append(goal);
        this.panel.append(box);
      }
    }
    this.panel.append(...solvedBoxes);
    this.panel.append(h('p', { class: 'hint' }, 'Each goal is a ? in the program: above the line, the variables it may use, with their types; below it, the type the term must have, as the checker knows it from the surroundings (bidirectional checking). A definition with open goals is accepted as incomplete: the items after it may use it, but it doesn\'t compute.'));
    fitChains(this.panel);
  }

  // ---------- Elaborate (chapter 22) ----------

  private renderElab() {
    const res = this.res!;
    const items = res.items.filter((it) => it.metas?.length);
    if (!items.length) {
      this.panel.append(h('p', { class: 'hint' }, 'Nothing to fill in: the program has no _, no ?, and no implicit arguments.'));
      return;
    }
    for (const it of items) {
      const box = h('div', { class: 'elab-item' });
      box.append(h('p', { class: 'termhead' }, h('strong', {}, it.name ?? 'the result'), h('span', { class: 'muted' }, `, line ${it.line}`)));
      if (it.elab) box.append(h('div', { class: 'term' }, printD(it.elab)));
      else box.append(h('p', { class: 'bad' }, itemError(it)?.error ?? 'type error'));
      const metas = [...it.metas!].sort((a, b) => (a.order ?? Infinity) - (b.order ?? Infinity));
      const table = h('table', { class: 'elab-table' });
      table.append(h('thead', {}, h('tr', {}, h('th', {}, 'unknown'), h('th', {}, 'stands for'), h('th', {}, 'type'), h('th', {}, 'solution'), h('th', {}, 'found by solving'))));
      const body = h('tbody', {});
      for (const m of metas) body.append(this.metaRow(m));
      table.append(body);
      box.append(h('div', { class: 'cube-scroll' }, table));
      this.panel.append(box);
    }
    this.panel.append(h('p', { class: 'hint' }, 'Each _, each ?, and each implicit argument left out becomes an unknown. The table lists them in the order unification solved them; the last column is the equation that solved each one, with the solutions found so far filled in. An unknown applied to distinct variables, ?P y e ≡ T, is solved by ?P := λy e. T; any other equation with an unknown is put aside, and tried again later.'));
  }

  private metaRow(m: Meta): HTMLElement {
    const sol = m.solution ? h('code', {}, printD(m.solution)) : h('span', { class: m.kind === 'goal' ? 'muted' : 'bad' }, m.kind === 'goal' ? 'open goal' : 'not found');
    const by = h('span', {});
    if (m.solvedBy) by.append(h('code', {}, `${printD(m.solvedBy.left)} ≡ ${printD(m.solvedBy.right)}`));
    if (m.solvedIn) by.append(h('br', {}), h('span', { class: 'muted small' }, 'inside ', h('code', {}, `${printD(m.solvedIn.left, { implicits: false })} ≡ ${printD(m.solvedIn.right, { implicits: false })}`)));
    return h('tr', {}, h('td', {}, h('code', {}, m.name)), h('td', {}, m.label), h('td', {}, h('code', {}, this.show(m.type))), h('td', {}, sol), h('td', {}, by));
  }

  // ---------- Canonical forms ----------

  private renderCanon() {
    const res = this.res!;
    const mainIdx = this.program!.items.findIndex((i) => i.kind === 'main');
    const main = mainIdx >= 0 ? res.items[mainIdx] : null;
    if (!main || !main.term) {
      this.panel.append(h('p', { class: 'hint' }, 'End the program with a type (a line that is not a definition): this tab lists its canonical terms.'));
      return;
    }
    if (!main.type || main.type.tag !== 'Sort' || main.type.sort !== 'Type') {
      this.panel.append(h('p', { class: 'hint' }, main.type
        ? `The last line, ${clip(printD(main.term))}, is not a type: it has type ${this.show(main.type)}. End the program with a type, such as tm.`
        : 'The last line doesn\'t type check.'));
      return;
    }
    const sel = h('select', { 'aria-label': 'Largest size' }) as HTMLSelectElement;
    for (const n of SIZES) sel.append(h('option', { value: String(n) }, String(n)));
    if (!SIZES.includes(this.maxSize)) sel.append(h('option', { value: String(this.maxSize) }, String(this.maxSize)));
    sel.value = String(this.maxSize);
    sel.addEventListener('change', () => { this.maxSize = Number(sel.value); this.render(); });
    this.controls.append(h('label', {}, 'Size at most ', sel));
    const T = main.term;
    // the context: everything before the last line
    const r = canonicalForms(res.ctx, T, this.maxSize, 60);
    const n = r.terms.length;
    this.panel.append(h('p', { class: `status ${n ? 'good' : 'bad'}` },
      n === 0 ? `No canonical term of type ${this.show(T)} of size ${this.maxSize} or less`
        : `${r.partial ? 'At least ' : ''}${n} canonical term${n === 1 ? '' : 's'} of type ${this.show(T)} of size ${this.maxSize} or less`));
    const bySize = new Map<number, typeof r.terms>();
    for (const c of r.terms) bySize.set(c.size, [...(bySize.get(c.size) ?? []), c]);
    const list = h('dl', { class: 'canon-list' });
    for (const [size, cs] of bySize) {
      list.append(h('dt', {}, `size ${size}`, h('span', { class: 'muted' }, ` (${cs.length})`)));
      // as they are, without folding definitions back: canonical terms are made of constants and variables only
      for (const c of cs) list.append(h('dd', {}, h('code', {}, printD(c.term))));
    }
    this.panel.append(list);
    if (r.partial) this.panel.append(h('p', { class: 'hint warn-note' }, 'The search stopped before trying everything: there may be more terms of these sizes.'));
    this.panel.append(h('p', { class: 'hint' }, 'A canonical term has no β-redex, and a λ for each Π of its type (it is η-long): inside, a constant or a variable applied to all its arguments. The size counts the constants and variables. The search runs the signature as a logic program: to build a term of an atomic type, it tries each constant and each variable whose type ends in that family, solves the parameters that appear in the goal by unification, and searches for the others, the premises. Each term listed is checked again by the type checker.'));
  }

  // ---------- Equality (chapter 19) ----------

  private eqView(n: EqNode, depth = 0): ViewNode {
    return {
      conclusion: h('span', { class: 'judgment' }, h('span', { class: 'j-type' }, printD(n.left)), h('span', { class: 'j-turn' }, n.ok ? ' ≡ ' : ' ≢ '),
        h('span', { class: 'j-type' }, printD(n.right))),
      rule: n.rule,
      side: n.side,
      premises: n.premises.map((p) => this.eqView(p, depth + 1)),
      state: n.ok ? 'ok' : 'error',
      collapsed: depth >= 8 && n.ok,
    };
  }

  private renderEq() {
    const res = this.res!;
    const convs = res.convs.filter((c) => c.eq);
    if (!convs.length) {
      this.panel.append(h('p', { class: 'hint' }, 'The checker never compared two types written differently.'));
      return;
    }
    const pick = this.eqPick >= 0 && this.eqPick < convs.length ? this.eqPick : convs.length - 1;
    const sel = h('select', { 'aria-label': 'Which comparison' }) as HTMLSelectElement;
    for (const [i, c] of convs.entries()) {
      const item = res.items[c.item ?? 0];
      sel.append(h('option', { value: String(i) }, `${c.ok ? '✓' : '✗'} ${clip(`${printD(c.found)} ≡ ${printD(c.expected)}`)}${item?.name ? `  (in ${item.name})` : ''}`));
    }
    sel.value = String(pick);
    sel.addEventListener('change', () => { this.eqPick = Number(sel.value); this.render(); });
    this.controls.append(h('label', {}, 'Compare ', sel));
    const c = convs[pick];
    const ctx = printCtx(c.ctx, this.show);
    const nodes = eqNodes(c.eq!);
    this.panel.append(h('p', { class: `status ${c.ok ? 'good' : 'bad'}` }, c.ok ? 'Equal' : 'Not equal',
      h('span', { class: 'muted' }, ` (${times(nodes.filter((n) => n.rule === '≡-Whnf').length)} computed to weak head normal form, ${nodes.length} comparison${nodes.length === 1 ? '' : 's'})`)));
    if (ctx) this.panel.append(h('p', { class: 'hint' }, `In the context ${ctx}: these variables are unknown, so computation stops at them.`));
    this.panel.append(h('div', { class: 'dt-scroll' }, renderTree(this.eqView(c.eq!))));
    this.panel.append(h('p', { class: 'hint' }, 'Read from the bottom. ≡-Refl: the two sides are the same term (up to the names of bound variables), so nothing is computed. ≡-Whnf: compute both sides until their outermost constructor shows (weak head normal form). Then the heads are compared: the same constructor (≡-Pi, ≡-Succ, ≡-App…) means comparing what is under it, in order, with the same fresh variable under a binder; different heads (≢) mean the types are not equal. A neutral term, stuck on a variable, is only equal to a term stuck on the same variable in the same way. ≡-η compares a λ with a term that is not one, by applying both to a fresh variable, and ≡-η× a pair with a term that is not one, by their projections. Click a judgment to fold it.'));
  }

  // ---------- NbE (chapter 19) ----------

  private renderNbe() {
    const main = this.program!.items.find((i) => i.kind === 'main');
    if (!main?.term) {
      this.panel.append(h('p', { class: 'hint' }, 'End the program with an expression (a line that is not a definition): this tab evaluates it.'));
      return;
    }
    const defs = defsOf(this.res!.ctx);
    const ev = new Evaluator(defs);
    const scope = new Set<string>(defs.keys());
    for (const d of defs.values()) freeVars(d, scope);
    freeVars(main.term, scope);
    const row = (label: string, ...content: (HTMLElement | string)[]) => this.panel.append(h('p', { class: 'termhead' }, label), ...content.map((c) => typeof c === 'string' ? h('div', { class: 'term' }, c) : c));
    let v: Value;
    try {
      v = ev.eval(main.term);
    } catch (e) {
      if (!(e instanceof NormalizeError)) throw e;
      this.panel.append(h('p', { class: 'status bad' }, e.message));
      return;
    }
    row('1. Evaluate', printValue(v));
    this.panel.append(h('p', { class: 'hint' }, `${ev.steps} step${ev.steps === 1 ? '' : 's'}. ⟨…⟩ is a closure: the body of a binder, not yet run, with the values of the variables it uses from outside, as [x ↦ v]. A value that starts with a variable is neutral: something waits for that variable.`));
    // one level under the binder, to show where the fresh variable goes
    if (v.tag === 'VLam' || v.tag === 'VPi' || v.tag === 'VSigma') {
      const x = fresh(v.name, scope);
      try {
        const body = v.tag === 'VLam' ? ev.instantiate(v.body, vvar(x)) : ev.instantiate(v.cod, vvar(x));
        row(`2. Read back: apply the closure to a fresh variable ${x}, and evaluate its body`, printValue(body));
      } catch (e) { if (!(e instanceof NormalizeError)) throw e; }
    }
    try {
      const nf = readBack(ev, v, scope);
      row(`${v.tag === 'VLam' || v.tag === 'VPi' || v.tag === 'VSigma' ? '3' : '2'}. The normal form`, printD(nf));
      this.panel.append(h('p', { class: 'hint' }, `${ev.steps} steps in all. Reading back turns each value into a term: a closure by running its body on a fresh variable, a neutral value by reading back its variable and the arguments waiting on it.`));
    } catch (e) {
      if (!(e instanceof NormalizeError)) throw e;
      this.panel.append(h('p', { class: 'status bad' }, e.message));
    }
  }

  // ---------- Cube ----------

  private renderCube() {
    const prog = this.program!;
    const results = ALL_CORNERS.map((c) => checkPi(prog, c));
    const yes = (b: boolean | undefined) => b ? h('span', { class: 'good' }, '✓') : h('span', { class: 'muted' }, '·');
    const table = h('table', { class: 'cube-table' });
    const head = h('tr', {}, h('th', {}, ''));
    for (const c of ALL_CORNERS) {
      const b = h('button', { class: `linkish${c === this.corner ? ' on' : ''}`, title: `Check in ${c.name}` }, c.name);
      b.addEventListener('click', () => this.setCorner(c));
      head.append(h('th', { class: c === this.corner ? 'cur' : '' }, b));
    }
    table.append(h('thead', {}, head));
    const body = h('tbody', {});
    const rule = (label: string, f: (c: Corner) => boolean | undefined) => {
      const tr = h('tr', { class: 'rules' }, h('th', {}, label));
      for (const c of ALL_CORNERS) tr.append(h('td', { class: c === this.corner ? 'cur' : '' }, yes(f(c))));
      body.append(tr);
    };
    rule('(Type, Type)', () => true);
    rule('(Kind, Type)  terms on types', (c) => c.poly);
    rule('(Kind, Kind)  types on types', (c) => c.ops);
    rule('(Type, Kind)  types on terms', (c) => c.dep);
    rule('Type : Type', (c) => c.typeInType);
    for (const [i, it] of prog.items.entries()) {
      const tr = h('tr', { class: i === 0 ? 'first-item' : '' }, h('th', {}, h('code', {}, it.name ?? 'the result')));
      // the definitions an item uses: a ✗ there makes this one fail too
      const src = prog.items[i];
      const uses = new Set<string>();
      for (const t of [src.type, src.term]) if (t) freeVars(t, uses);
      for (const [k, c] of ALL_CORNERS.entries()) {
        const r = results[k].items[i];
        const failedDep = prog.items.slice(0, i).find((o, j) => o.name && uses.has(o.name) && !results[k].items[j].type);
        let cell: HTMLElement;
        if (r.type && !failedDep) cell = h('span', { class: 'good' }, '✓');
        else if (failedDep) cell = h('span', { class: 'muted', title: `uses ${failedDep.name}, which ${c.name} rejects` }, '–');
        else cell = h('span', { class: 'bad', title: itemError(r)?.error ?? 'type error' }, '✗');
        tr.append(h('td', { class: c === this.corner ? 'cur' : '' }, cell));
      }
      body.append(tr);
    }
    table.append(body);
    this.panel.append(h('div', { class: 'cube-scroll' }, table));
    this.panel.append(h('p', { class: 'hint' }, 'The program checked in each corner of the λ-cube, and in λ*, where Type : Type. The first rows say which Π rules (s₁, s₂) each system has: a Π whose variable has sort s₁ and whose body has sort s₂. Then ✓: the item is accepted; ✗: it is rejected (hover to see why); –: it uses an item that this system rejects. Click a system\'s name to check the program in it.'));
  }
}

const times = (n: number) => n === 0 ? 'never' : n === 1 ? 'once' : n === 2 ? 'twice' : `${n} times`;
const sameNf = (c: Conv) => !c.nfFound || !c.nfExpected || alphaEq(c.nfFound, c.nfExpected);
const clip = (s: string) => s.length > 60 ? s.slice(0, 57) + '…' : s;
/** A type, a type operator (from types to a type), or a type family (from values, and maybe types, to a type). */
function whatReturnsType(T: DTerm): string {
  if (T.tag === 'Sort') return 'a type';
  const doms: DTerm[] = [];
  while (T.tag === 'Pi') { doms.push(T.dom); T = T.cod; }
  return doms.every((d) => d.tag === 'Sort' || finalSort(d)) ? 'a type operator' : 'a type family';
}
function finalSort(T: DTerm): boolean {
  while (T.tag === 'Pi') T = T.cod;
  return T.tag === 'Sort';
}

customElements.define('tt-deplab', DepLab);
