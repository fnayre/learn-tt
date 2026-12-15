// The Lab of the linear λ-calculus (chapter 23): an editor, the types of the program's items,
// their derivations (with each context split, and each use of weakening and contraction), and
// the program checked with every combination of the two structural rules.

import { LIN_EXAMPLES, linExampleById, type LinExample } from '../lib/examples';
import {
  type Discipline, type LDeriv, type LItemResult, type LProgram, DISCIPLINES, LINEAR, LIN_KEYWORDS, checkLinear, disciplineByName, firstError,
  printContext, printTerm, printType, tryParseLinear,
} from '../lib/linear';
import { h } from './dom';
import { type Annotation, createEditor } from './editor';
import { type ViewNode, renderTree } from './tree';

type Tab = 'types' | 'tree' | 'disc';
const TAB_NAMES: Record<Tab, string> = { types: 'Types', tree: 'Derivation', disc: 'Disciplines' };
const SPEC = { keywords: LIN_KEYWORDS, isType: (w: string) => /^[A-Z]/.test(w) };
const RULES = (d: Discipline) => [d.weakening ? 'weakening' : '', d.contraction ? 'contraction' : ''].filter(Boolean).join(' and ') || 'no weakening, no contraction';
const discOf = (e: LinExample) => disciplineByName(e.discipline ?? 'linear') ?? LINEAR;

class LinLab extends HTMLElement {
  private tabs: Tab[] = [];
  private tab: Tab = 'types';
  private examples: LinExample[] = [];
  private editor!: ReturnType<typeof createEditor>;
  private program: LProgram | null = null;
  private res: LItemResult[] = [];
  private disc: Discipline = LINEAR;
  private discSelect!: HTMLSelectElement;
  private treeItem = -1;
  private timer: number | undefined;
  private tabBar!: HTMLElement;
  private controls!: HTMLElement;
  private panel!: HTMLElement;

  connectedCallback() {
    if (this.editor) return;
    this.tabs = (this.dataset.tabs?.split(',') as Tab[] | undefined) ?? ['types', 'tree', 'disc'];
    this.tab = (this.dataset.tab as Tab) ?? this.tabs[0];
    const ids = this.dataset.examples?.split(',') ?? (this.dataset.example ? [this.dataset.example] : undefined);
    this.examples = ids ? ids.map((id) => linExampleById(id)!).filter(Boolean) : LIN_EXAMPLES;
    const first = linExampleById(this.dataset.example ?? '') ?? this.examples[0];
    if (this.dataset.item) this.treeItem = Number(this.dataset.item);

    const select = h('select', { 'aria-label': 'Example' });
    for (const e of this.examples) select.append(h('option', { value: e.id }, e.title));
    if (this.examples.length < 2) select.hidden = true;
    select.value = first.id;
    this.disc = disciplineByName(this.dataset.discipline ?? '') ?? discOf(first);
    select.addEventListener('change', () => {
      const e = linExampleById(select.value)!;
      this.setDisc(discOf(e), false);
      this.editor.setDoc(e.source);
      this.treeItem = -1;
      this.analyze();
    });

    const ds = h('select', { 'aria-label': 'Structural rules' }) as HTMLSelectElement;
    for (const d of DISCIPLINES) ds.append(h('option', { value: d.name }, `${d.name} (${RULES(d)})`));
    ds.value = this.disc.name;
    ds.addEventListener('change', () => this.setDisc(disciplineByName(ds.value)!));
    this.discSelect = ds;
    const toolbar = h('div', { class: 'toolbar' }, select, h('label', { class: 'corner-pick' }, 'Check as ', ds));

    this.tabBar = h('div', { class: 'tabs', role: 'tablist' });
    for (const t of this.tabs) {
      const b = h('button', { role: 'tab', 'aria-selected': String(t === this.tab) }, TAB_NAMES[t]);
      b.addEventListener('click', () => { this.tab = t; this.render(); });
      this.tabBar.append(b);
    }
    if (this.tabs.length < 2) this.tabBar.hidden = true;
    toolbar.append(this.tabBar);
    const editorBox = h('div', { class: 'editor' });
    this.controls = h('div', { class: 'controls' });
    this.panel = h('div', { class: 'panel' });
    this.replaceChildren(toolbar, editorBox, this.controls, this.panel);
    this.editor = createEditor(editorBox, first.source, () => {
      clearTimeout(this.timer);
      this.timer = window.setTimeout(() => this.analyze(), 350);
    }, { spec: SPEC });
    this.analyze();
  }

  private setDisc(d: Discipline, analyze = true) {
    this.disc = d;
    this.discSelect.value = d.name;
    if (analyze) this.analyze();
  }

  private analyze() {
    const parsed = tryParseLinear(this.editor.getDoc());
    if (!parsed.ok) {
      this.program = null;
      this.res = [];
      this.editor.decorate(new Map([[parsed.error.line, { text: parsed.error.message, cls: 'bad' }]]), new Map([[parsed.error.line, 'cm-line-error']]));
    } else {
      this.program = parsed.program;
      this.res = checkLinear(parsed.program, this.disc);
      const ann = new Map<number, Annotation>(), lines = new Map<number, string>();
      for (const r of this.res) {
        const name = r.item.name ? `${r.item.name} ` : '';
        if (r.type) ann.set(r.item.line, { text: `${name}: ${printType(r.type)}`, cls: 'good' });
        else {
          ann.set(r.item.line, { text: r.error ?? 'type error', cls: 'bad' });
          lines.set(r.item.line, 'cm-line-error');
        }
      }
      this.editor.decorate(ann, lines);
      if (this.treeItem >= this.res.length) this.treeItem = -1;
    }
    this.render();
  }

  private render() {
    for (const [i, b] of [...this.tabBar.children].entries()) b.setAttribute('aria-selected', String(this.tabs[i] === this.tab));
    this.controls.replaceChildren();
    this.panel.replaceChildren();
    if (!this.program) {
      this.panel.append(h('p', { class: 'status bad' }, 'Syntax error'), h('p', { class: 'hint' }, 'Fix the highlighted line to continue.'));
      return;
    }
    switch (this.tab) {
      case 'types': return this.renderTypes();
      case 'tree': return this.renderTree();
      case 'disc': return this.renderDisc();
    }
  }

  // ---------- Types ----------

  private renderTypes() {
    const ok = this.res.every((r) => r.type);
    this.panel.append(h('p', { class: `status ${ok ? 'good' : 'bad'}` }, `${ok ? 'Well typed' : 'Ill typed'}, as ${this.disc.name} types (${RULES(this.disc)})`));
    const list = h('ul', { class: 'types-list' });
    for (const [i, r] of this.res.entries()) {
      const li = h('li', {}, h('span', { class: 'ln' }, `line ${r.item.line}`), ' ', h('strong', {}, r.item.name ?? 'the result'), ' ');
      if (r.type) {
        li.append(h('span', { class: 'j-colon' }, ': '), h('code', { class: 'j-type' }, printType(r.type)));
        if (r.item.kind === 'axiom') li.append(h('span', { class: 'muted' }, ' (axiom)'));
      } else li.append(h('span', { class: 'bad' }, r.error ?? 'type error'));
      if (this.tabs.includes('tree') && r.derivation) {
        const b = h('button', { class: 'linkish' }, 'derivation');
        b.addEventListener('click', () => { this.treeItem = i; this.tab = 'tree'; this.render(); });
        li.append(' ', b);
      }
      list.append(li);
    }
    this.panel.append(list);
  }

  // ---------- Derivation ----------

  private judgment(d: LDeriv): HTMLElement {
    const ctx = printContext(d.gamma, d.delta);
    return h('span', { class: 'judgment' },
      h('span', { class: ctx ? 'j-ctx' : 'j-ctx muted' }, ctx || '·'), ' ', h('span', { class: 'j-turn' }, '⊢'), ' ',
      h('span', { class: 'j-term' }, printTerm(d.term)), h('span', { class: 'j-colon' }, ' : '),
      h('span', { class: d.type ? 'j-type' : 'j-type unknown' }, d.type ? printType(d.type) : '?'));
  }

  private view(d: LDeriv, depth = 0): ViewNode {
    const structural = d.rule === 'Weakening' || d.rule === 'Contraction';
    return {
      conclusion: this.judgment(d),
      rule: structural || (d.side && d.premises.length) ? `${d.rule}  ${d.side ?? ''}`.trim() : d.rule,
      side: d.premises.length || structural ? undefined : d.side,
      premises: d.premises.map((p) => this.view(p, depth + 1)),
      state: d.error ? 'error' : d.type ? 'ok' : 'blocked',
      message: d.error || undefined,
      collapsed: depth >= 8 && !firstError(d),
    };
  }

  private renderTree() {
    const items = this.res.map((r, i) => [r, i] as const).filter(([r]) => r.derivation);
    if (!items.length) {
      this.panel.append(h('p', { class: 'hint' }, 'Only axioms here: an axiom has no derivation.'));
      return;
    }
    const idx = this.treeItem >= 0 && this.res[this.treeItem]?.derivation ? this.treeItem : items.at(-1)![1];
    if (items.length > 1) {
      const sel = h('select', { 'aria-label': 'Which item' });
      for (const [r, i] of items) sel.append(h('option', { value: String(i) }, r.item.name ?? 'the result'));
      sel.value = String(idx);
      sel.addEventListener('change', () => { this.treeItem = Number(sel.value); this.render(); });
      this.controls.append(h('label', {}, 'Derivation of ', sel));
    }
    this.panel.append(h('div', { class: 'dt-scroll' }, renderTree(this.view(this.res[idx].derivation!))));
    this.panel.append(h('p', { class: 'hint' }, 'Each judgment lists only the linear variables its term uses: a rule with two premises splits them between the two (T-App, T-Pair, T-Let…), except T-With, T-If and T-Case, whose branches share them. Unrestricted variables, bound by let !x, come first, before a “;”, and every premise gets all of them. Weakening adds a variable that goes unused; Contraction lists a variable twice above its bar, one for each premise that uses it. Axioms and definitions (T-Global) can be used any number of times, and are not shown in the context. Click a judgment to fold it.'));
  }

  // ---------- Disciplines ----------

  private renderDisc() {
    const prog = this.program!;
    const results = DISCIPLINES.map((d) => checkLinear(prog, d));
    const yes = (b: boolean) => b ? h('span', { class: 'good' }, '✓') : h('span', { class: 'muted' }, '·');
    const table = h('table', { class: 'cube-table' });
    const head = h('tr', {}, h('th', {}, ''));
    for (const d of DISCIPLINES) {
      const b = h('button', { class: `linkish${d === this.disc ? ' on' : ''}`, title: `Check as ${d.name} types` }, d.name);
      b.addEventListener('click', () => this.setDisc(d));
      head.append(h('th', { class: d === this.disc ? 'cur' : '' }, b));
    }
    table.append(h('thead', {}, head));
    const body = h('tbody', {});
    const rule = (label: string, f: (d: Discipline) => boolean) => {
      const tr = h('tr', { class: 'rules' }, h('th', {}, label));
      for (const d of DISCIPLINES) tr.append(h('td', { class: d === this.disc ? 'cur' : '' }, yes(f(d))));
      body.append(tr);
    };
    rule('weakening  (unused)', (d) => d.weakening);
    rule('contraction  (used twice)', (d) => d.contraction);
    const usage = h('tr', { class: 'rules' }, h('th', {}, 'each variable is used'));
    for (const d of DISCIPLINES) usage.append(h('td', { class: d === this.disc ? 'cur' : '' }, h('span', { class: 'muted small' }, d.blurb)));
    body.append(usage);
    for (const [i, it] of prog.items.entries()) {
      if (it.kind === 'axiom') continue;
      const tr = h('tr', { class: i === prog.items.findIndex((x) => x.kind !== 'axiom') ? 'first-item' : '' }, h('th', {}, h('code', {}, it.name ?? 'the result')));
      for (const [k, d] of DISCIPLINES.entries()) {
        const r = results[k][i];
        const cell = r.type ? h('span', { class: 'good' }, '✓') : h('span', { class: 'bad', title: r.error ?? 'type error' }, '✗');
        tr.append(h('td', { class: d === this.disc ? 'cur' : '' }, cell));
      }
      body.append(tr);
    }
    table.append(body);
    this.panel.append(h('div', { class: 'cube-scroll' }, table));
    this.panel.append(h('p', { class: 'hint' }, 'The program checked with each combination of the two structural rules. ✓: the item is accepted; ✗: it is rejected (hover to see why). Click a discipline\'s name to check the program with it.'));
  }
}

customElements.define('tt-linlab', LinLab);
