// The Lab of Hoare logic (chapter 25): an editor, the verification conditions of each procedure with
// their verdicts (proved, a counterexample, or unknown), the proof outline of one procedure, and a
// run of one procedure on one input, with its annotations checked as it goes.

import { HOARE_EXAMPLES, hoareExampleById, type HoareExample } from '../lib/examples';
import { type Goal, type HProgram, type ProcResult, HOARE_KEYWORDS, flatHyps, parseArgs, printFormula, runProc, tryParseHoare, vcStatus, verifyProgram } from '../lib/hoare';
import { h } from './dom';
import { type Annotation, createEditor } from './editor';

type Tab = 'check' | 'outline' | 'run';
const TAB_NAMES: Record<Tab, string> = { check: 'Proof obligations', outline: 'Proof outline', run: 'Run' };
const SPEC = { keywords: HOARE_KEYWORDS, isType: () => false, lineComment: '//' };
const MAX_ROWS = 300;

const verdict = (r: ProcResult) => r.ok
  ? (r.total ? 'verified' : 'verified, if it terminates (partial correctness)')
  : `${r.goals.filter((g) => g.status !== 'proved').length} of ${r.goals.length} goals not proved`;

class HoareLab extends HTMLElement {
  private tabs: Tab[] = [];
  private tab: Tab = 'check';
  private examples: HoareExample[] = [];
  private editor!: ReturnType<typeof createEditor>;
  private program: HProgram | null = null;
  private res: ProcResult[] = [];
  private procName = '';
  private args = new Map<string, string>();
  private timer: number | undefined;
  private tabBar!: HTMLElement;
  private controls!: HTMLElement;
  private panel!: HTMLElement;

  connectedCallback() {
    if (this.editor) return;
    this.tabs = (this.dataset.tabs?.split(',') as Tab[] | undefined) ?? ['check', 'outline', 'run'];
    this.tab = (this.dataset.tab as Tab) ?? this.tabs[0];
    const ids = this.dataset.examples?.split(',') ?? (this.dataset.example ? [this.dataset.example] : undefined);
    this.examples = ids ? ids.map((id) => hoareExampleById(id)!).filter(Boolean) : HOARE_EXAMPLES;
    const first = hoareExampleById(this.dataset.example ?? '') ?? this.examples[0];
    this.pick(first, this.dataset.proc);

    const select = h('select', { 'aria-label': 'Example' });
    for (const e of this.examples) select.append(h('option', { value: e.id }, e.title));
    if (this.examples.length < 2) select.hidden = true;
    select.value = first.id;
    select.addEventListener('change', () => {
      const e = hoareExampleById(select.value)!;
      this.pick(e);
      this.editor.setDoc(e.source);
      this.analyze();
    });
    const toolbar = h('div', { class: 'toolbar' }, select);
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
      this.timer = window.setTimeout(() => this.analyze(), 400);
    }, { spec: SPEC });
    this.analyze();
  }

  private pick(e: HoareExample, proc?: string) {
    this.procName = proc ?? e.proc ?? '';
    this.args = new Map();
    if (e.args && this.procName) this.args.set(this.procName, e.args);
  }

  private analyze() {
    const parsed = tryParseHoare(this.editor.getDoc());
    if (!parsed.ok) {
      this.program = null;
      this.res = [];
      this.editor.decorate(new Map([[parsed.error.line, { text: parsed.error.message, cls: 'bad' }]]), new Map([[parsed.error.line, 'cm-line-error']]));
    } else {
      this.program = parsed.program;
      this.res = verifyProgram(parsed.program);
      const ann = new Map<number, Annotation>(), lines = new Map<number, string>();
      for (const r of this.res) {
        ann.set(r.proc.line, r.ok ? { text: r.total ? '✓ verified' : '✓ verified (partial)', cls: 'good' } : { text: '✗ not verified', cls: 'bad' });
        for (const g of r.goals) {
          if (g.status === 'proved') continue;
          const text = `${g.status === 'failed' ? '✗' : '?'} ${g.label.replace(/ \(line \d+\)$/, '')}`;
          const prev = ann.get(g.line);
          ann.set(g.line, { text: prev && prev.cls === 'bad' && g.line !== r.proc.line ? (prev.text.includes(text) ? prev.text : `${prev.text} · ${text}`) : text, cls: 'bad' });
          lines.set(g.line, 'cm-line-error');
        }
      }
      this.editor.decorate(ann, lines);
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
    if (!this.res.length) { this.panel.append(h('p', { class: 'hint' }, 'Write a procedure: proc name(params) requires … ensures … { … }')); return; }
    if (this.tab === 'check') this.renderCheck(); else this.renderOne();
  }

  // ---------- Proof obligations ----------

  private goalItem(g: Goal) {
    const icon = g.status === 'proved' ? h('span', { class: 'good' }, '✓ ') : g.status === 'failed' ? h('span', { class: 'bad' }, '✗ ') : h('span', { class: 'warn-note' }, '? ');
    const li = h('li', { class: `hoare-goal ${g.status}` }, icon, h('span', {}, g.label));
    const hyps = flatHyps(g.hyps);
    const seq = h('div', { class: 'hoare-seq' });
    for (const x of hyps) seq.append(h('div', {}, h('code', {}, printFormula(x))));
    if (!hyps.length) seq.append(h('div', { class: 'muted small' }, 'no hypotheses'));
    seq.append(h('div', { class: 'hoare-turnstile' }, h('code', {}, `⊢ ${printFormula(g.goal)}`)));
    if (g.status === 'proved') {
      const d = h('details', {}, h('summary', {}, h('code', {}, printFormula(g.goal))), seq);
      li.append(d);
    } else {
      li.append(seq);
      if (g.cex) li.append(h('div', { class: 'bad small' }, g.cex.length ? `Counterexample: ${g.cex.map(([x, v]) => `${x} = ${v}`).join(', ')}. With these values every hypothesis is true and the goal is false.` : 'The goal is false.'));
      else li.append(h('div', { class: 'warn-note small' }, 'Not proved, and no counterexample found: the prover only knows linear arithmetic, and treats a product like i*i as an unknown of its own.'));
    }
    return li;
  }

  private renderCheck() {
    const bad = this.res.filter((r) => !r.ok).length;
    this.panel.append(h('p', { class: `status ${bad ? 'bad' : 'good'}` }, bad ? `${bad} of ${this.res.length} procedures not verified` : this.res.length > 1 ? 'Every procedure is verified' : `${this.res[0].proc.name} is ${verdict(this.res[0])}`));
    for (const r of this.res) {
      const head = h('p', { class: 'hoare-proc' }, h('span', { class: 'ln' }, `line ${r.proc.line} `), r.ok ? h('span', { class: 'good' }, '✓ ') : h('span', { class: 'bad' }, '✗ '), h('code', {}, r.proc.name), ` ${verdict(r)}`);
      for (const t of ['outline', 'run'] as Tab[]) {
        if (!this.tabs.includes(t)) continue;
        const b = h('button', { class: 'linkish' }, t === 'outline' ? 'outline' : 'run');
        b.addEventListener('click', () => { this.procName = r.proc.name; this.tab = t; this.render(); });
        head.append(' ', b);
      }
      this.panel.append(head);
      const list = h('ul', { class: 'hoare-goals' });
      for (const g of r.goals) list.append(this.goalItem(g));
      if (!r.goals.length) list.append(h('li', { class: 'muted small' }, 'Nothing to prove: every verification condition is true.'));
      this.panel.append(list);
    }
    this.panel.append(h('p', { class: 'hint' }, 'Each goal is one conjunct of a verification condition: from the hypotheses (above the line), prove the goal (after ⊢). The prover decides linear integer arithmetic; when it fails, it searches small numbers for a counterexample. A counterexample to a loop goal may be a state that no run reaches: then the invariant is too weak to rule it out.'));
  }

  // ---------- Outline and Run: one procedure ----------

  private renderOne() {
    const r = this.res.find((x) => x.proc.name === this.procName) ?? this.res.find((x) => !x.ok) ?? this.res[0];
    this.procName = r.proc.name;
    const sel = h('select', { 'aria-label': 'Which procedure' }) as HTMLSelectElement;
    for (const x of this.res) sel.append(h('option', { value: x.proc.name }, `${x.proc.name}${x.ok ? '' : ' ✗'}`));
    sel.value = r.proc.name;
    sel.addEventListener('change', () => { this.procName = sel.value; this.render(); });
    this.controls.append(h('label', {}, 'Procedure ', sel));
    if (this.tab === 'outline') this.renderOutline(r); else this.renderRun(r);
  }

  private renderOutline(r: ProcResult) {
    this.panel.append(h('p', { class: `status ${r.ok ? 'good' : 'bad'}` }, `${r.proc.name} is ${verdict(r)}`));
    const box = h('div', { class: 'hoare-outline' });
    for (const l of r.outline) {
      const pad = `padding-left:${l.depth * 1.4}em`;
      if (l.kind === 'code') { box.append(h('div', { class: 'ol-code', style: pad }, l.text)); continue; }
      const row = h('div', { class: 'ol-cond', style: pad });
      if (l.vc !== undefined) {
        const st = vcStatus(r, l.vc);
        row.append(h('span', { class: `ol-arrow ${st === 'proved' ? 'good' : st === 'failed' ? 'bad' : 'warn-note'}`, title: st === 'proved' ? 'the assertion above implies this one: proved' : 'the assertion above does not imply this one (see Proof obligations)' }, `⇒ ${st === 'proved' ? '✓' : st === 'failed' ? '✗' : '?'} `));
      }
      row.append(`{ ${l.text} }`);
      if (l.note) row.append(h('span', { class: 'ol-note' }, `  ${l.note}`));
      box.append(row);
    }
    this.panel.append(h('div', { class: 'cube-scroll' }, box));
    this.panel.append(h('p', { class: 'hint' }, 'Read it from the bottom up: each assertion { … } is the weakest precondition of the statement below it, for the assertion below that statement. An arrow ⇒ marks a verification condition: the assertion above it must imply the one after it.'));
  }

  private renderRun(r: ProcResult) {
    const p = r.proc;
    const input = h('input', { type: 'text', 'aria-label': 'Arguments', size: '28' }) as HTMLInputElement;
    input.value = this.args.get(p.name) ?? p.params.map((x) => `${x} = 3`).join(', ');
    const run = () => { this.args.set(p.name, input.value); this.renderRunResult(p, input.value, out); };
    input.addEventListener('change', run);
    const btn = h('button', {}, 'Run');
    btn.addEventListener('click', run);
    this.controls.append(h('label', {}, 'Arguments ', input), btn);
    const out = h('div', {});
    this.panel.append(out);
    run();
  }

  private renderRunResult(p: ProcResult['proc'], text: string, out: HTMLElement) {
    const res = runProc(p, parseArgs(text));
    const ok = res.outcome === 'ok';
    out.replaceChildren(h('p', { class: `status ${ok ? 'good' : res.outcome === 'pre' ? 'warn-note' : 'bad'}` }, res.message));
    const table = h('table', { class: 'hoare-run' });
    const head = h('tr', {}, h('th', { class: 'ln' }, 'line'), h('th', {}, 'statement'));
    for (const v of res.vars) head.append(h('th', {}, h('code', {}, v)));
    head.append(h('th', {}, 'check'));
    table.append(h('thead', {}, head));
    const body = h('tbody', {});
    const rows = res.rows.length > MAX_ROWS ? [...res.rows.slice(0, MAX_ROWS - 20), null, ...res.rows.slice(-20)] : res.rows;
    for (const row of rows) {
      if (!row) { body.append(h('tr', {}, h('td', { colspan: String(res.vars.length + 3), class: 'muted' }, `… ${res.rows.length - MAX_ROWS} more rows …`))); continue; }
      const env = new Map(row.env);
      const tr = h('tr', { class: row.bad ? 'err' : '' }, h('td', { class: 'ln' }, String(row.line)), h('td', { class: 'stmt' }, h('code', { style: `padding-left:${row.depth * 1.1}em` }, row.text)));
      for (const v of res.vars) tr.append(h('td', { class: 'num' }, env.has(v) ? String(env.get(v)) : ''));
      tr.append(h('td', { class: `small ${row.bad ? 'bad' : 'muted'}` }, row.note ?? ''));
      body.append(tr);
    }
    table.append(body);
    out.append(h('div', { class: 'cube-scroll' }, table));
    out.append(h('p', { class: 'hint' }, 'One run, on one input: the values of the variables after each statement, with each annotation checked when the run reaches it. A run checks one input; a proof covers them all.'));
  }
}

customElements.define('tt-hoarelab', HoareLab);
