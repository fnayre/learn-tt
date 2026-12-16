// The Lab of separation logic (chapter 26): an editor, each procedure's verdict with its problems
// (memory faults, leaks, assertions that don't hold), and the symbolic execution of one procedure:
// the symbolic heap after each statement, as a formula and as a diagram of boxes and arrows.

import { SEP_EXAMPLES, sepExampleById, type SepExample } from '../lib/examples';
import { type HeapNode, type SProgram, type SState, type SepResult, type TraceRow, SEP_KEYWORDS, heapView, printAssertion, printAtom, problemLabel, tryParseSep, verifyProgram } from '../lib/seplogic';
import { h } from './dom';
import { type Annotation, createEditor } from './editor';

type Tab = 'check' | 'trace';
const TAB_NAMES: Record<Tab, string> = { check: 'Verification', trace: 'Heaps' };
const SPEC = { keywords: SEP_KEYWORDS, isType: () => false, lineComment: '//' };

class SepLab extends HTMLElement {
  private tabs: Tab[] = [];
  private tab: Tab = 'check';
  private examples: SepExample[] = [];
  private editor!: ReturnType<typeof createEditor>;
  private program: SProgram | null = null;
  private res: SepResult[] = [];
  private procName = '';
  /** The selected row of the trace, by index; -1 for the default. */
  private row = -1;
  private wantLine: number | undefined;
  private timer: number | undefined;
  private tabBar!: HTMLElement;
  private controls!: HTMLElement;
  private panel!: HTMLElement;

  connectedCallback() {
    if (this.editor) return;
    this.tabs = (this.dataset.tabs?.split(',') as Tab[] | undefined) ?? ['check', 'trace'];
    this.tab = (this.dataset.tab as Tab) ?? this.tabs[0];
    const ids = this.dataset.examples?.split(',') ?? (this.dataset.example ? [this.dataset.example] : undefined);
    this.examples = ids ? ids.map((id) => sepExampleById(id)!).filter(Boolean) : SEP_EXAMPLES;
    const first = sepExampleById(this.dataset.example ?? '') ?? this.examples[0];
    this.procName = this.dataset.proc ?? first.proc ?? '';
    if (this.dataset.line) this.wantLine = Number(this.dataset.line);

    const select = h('select', { 'aria-label': 'Example' });
    for (const e of this.examples) select.append(h('option', { value: e.id }, e.title));
    if (this.examples.length < 2) select.hidden = true;
    select.value = first.id;
    select.addEventListener('change', () => {
      const e = sepExampleById(select.value)!;
      this.procName = e.proc ?? '';
      this.row = -1;
      this.wantLine = undefined;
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

  private analyze() {
    const parsed = tryParseSep(this.editor.getDoc());
    if (!parsed.ok) {
      this.program = null;
      this.res = [];
      this.editor.decorate(new Map([[parsed.error.line, { text: parsed.error.message, cls: 'bad' }]]), new Map([[parsed.error.line, 'cm-line-error']]));
    } else {
      this.program = parsed.program;
      this.res = verifyProgram(parsed.program);
      const ann = new Map<number, Annotation>(), lines = new Map<number, string>();
      for (const r of this.res) {
        ann.set(r.proc.line, r.ok ? { text: '✓ verified', cls: 'good' } : { text: '✗ not verified', cls: 'bad' });
        for (const p of r.problems) {
          const text = `✗ ${problemLabel(p)}`;
          const prev = ann.get(p.line);
          ann.set(p.line, { text: prev && prev.cls === 'bad' && p.line !== r.proc.line && !prev.text.includes(text) ? `${prev.text} · ${text}` : text, cls: 'bad', title: p.message });
          lines.set(p.line, 'cm-line-error');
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
    if (this.tab === 'check') this.renderCheck(); else this.renderTrace();
  }

  // ---------- Verification ----------

  private renderCheck() {
    const bad = this.res.filter((r) => !r.ok).length;
    this.panel.append(h('p', { class: `status ${bad ? 'bad' : 'good'}` }, bad ? `${bad} of ${this.res.length} procedures not verified` : this.res.length > 1 ? 'Every procedure is verified' : `${this.res[0].proc.name} is verified`));
    for (const r of this.res) {
      const head = h('p', { class: 'hoare-proc' }, h('span', { class: 'ln' }, `line ${r.proc.line} `), r.ok ? h('span', { class: 'good' }, '✓ ') : h('span', { class: 'bad' }, '✗ '), h('code', {}, r.proc.name), r.ok ? ' verified: no memory fault, no leak, and the postcondition holds' : '');
      if (this.tabs.includes('trace')) {
        const b = h('button', { class: 'linkish' }, 'heaps');
        b.addEventListener('click', () => { this.procName = r.proc.name; this.row = -1; this.tab = 'trace'; this.render(); });
        head.append(' ', b);
      }
      this.panel.append(head);
      if (!r.problems.length) continue;
      const list = h('ul', { class: 'hoare-goals' });
      for (const p of r.problems) {
        const li = h('li', { class: 'hoare-goal failed' }, h('span', { class: 'bad' }, '✗ '), h('span', {}, `${problemLabel(p)}, line ${p.line}: `), p.message);
        const seq = h('div', { class: 'hoare-seq' }, h('div', { class: 'muted small' }, 'the symbolic heap was'), h('div', {}, h('code', {}, p.state)));
        if (p.steps?.length) {
          const d = h('details', {}, h('summary', {}, 'what the prover matched'), h('ul', { class: 'sep-steps' }, ...p.steps.map((s) => h('li', {}, s))));
          seq.append(d);
        }
        li.append(seq);
        list.append(li);
      }
      this.panel.append(list);
    }
    this.panel.append(h('p', { class: 'hint' }, 'The verifier runs each procedure on symbolic heaps, from its precondition. Each read, write or free must find its cell in the current heap; each call takes the callee\'s precondition out of the heap and leaves the rest, the frame, untouched; at the end, the heap must match the postcondition with nothing left over.'));
  }

  // ---------- Heaps: the trace of one procedure ----------

  private renderTrace() {
    const r = this.res.find((x) => x.proc.name === this.procName) ?? this.res.find((x) => !x.ok) ?? this.res[0];
    if (r.proc.name !== this.procName) this.row = -1;
    this.procName = r.proc.name;
    const sel = h('select', { 'aria-label': 'Which procedure' }) as HTMLSelectElement;
    for (const x of this.res) sel.append(h('option', { value: x.proc.name }, `${x.proc.name}${x.ok ? '' : ' ✗'}`));
    sel.value = r.proc.name;
    sel.addEventListener('change', () => { this.procName = sel.value; this.row = -1; this.render(); });
    this.controls.append(h('label', {}, 'Procedure ', sel));
    this.panel.append(h('p', { class: `status ${r.ok ? 'good' : 'bad'}` }, r.ok ? `${r.proc.name} is verified` : `${r.proc.name}: ${r.problems.map((p) => problemLabel(p)).join(', ')}`));

    if (this.row < 0 || this.row >= r.trace.length) {
      const byLine = this.wantLine !== undefined ? r.trace.findIndex((t) => t.line === this.wantLine) : -1;
      this.wantLine = undefined;
      const bad = r.trace.findIndex((t) => t.bad);
      this.row = byLine >= 0 ? byLine : bad >= 0 ? bad : r.trace.length - 1;
    }
    const list = h('ol', { class: 'sep-trace' });
    const picture = h('div', { class: 'sep-picture' });
    const show = () => {
      for (const [i, li] of [...list.children].entries()) li.classList.toggle('current', i === this.row);
      picture.replaceChildren(...this.drawRow(r, r.trace[this.row]));
    };
    for (const [i, t] of r.trace.entries()) {
      const li = h('li', { class: t.bad ? 'err' : '' },
        h('span', { class: 'ln' }, String(t.line)),
        h('code', { class: 'stmt', style: `padding-left:${t.depth * 1.1}em` }, t.text),
        h('code', { class: 'heap' }, t.states.length ? t.states.map(printAssertion).join('  ‖  ') : '(no path reaches here)'));
      li.addEventListener('click', () => { this.row = i; show(); });
      list.append(li);
    }
    this.panel.append(h('div', { class: 'sep-scroll' }, list), picture);
    show();
    this.panel.append(h('p', { class: 'hint' }, 'Click a line to draw its heap. Each box is one part of the heap, separate from the others: a cell, or a list of any length (dashed). Names above a box are the variables that hold its address; grey boxes are the frame, which a call or a loop leaves untouched. With several paths (after an if), each one has its own heap, separated by ‖.'));
  }

  private drawRow(r: SepResult, t: TraceRow): HTMLElement[] {
    const out: HTMLElement[] = [h('p', { class: 'sep-pic-title' }, h('span', { class: 'ln' }, `line ${t.line} `), h('code', {}, t.text), t.note ? h('span', { class: t.bad ? 'bad small' : 'muted small' }, `  ${t.note}`) : '')];
    if (!t.states.length) { out.push(h('p', { class: 'muted small' }, 'No path reaches this point.')); return out; }
    t.states.forEach((s, i) => out.push(this.drawHeap(s, r.vars, t.frames?.[i] ?? [], t.states.length > 1 ? `path ${i + 1}` : '')));
    return out;
  }

  private drawHeap(s: SState, vars: string[], frame: ReturnType<typeof heapView>['nodes'][number]['atom'][], title: string): HTMLElement {
    const view = heapView(s, vars, frame);
    const box = h('div', { class: 'sep-heap' });
    if (title) box.append(h('div', { class: 'muted small' }, title));
    if (!view.nodes.length) box.append(h('div', { class: 'sep-emp' }, 'emp: the heap is empty'));
    const rows = h('div', { class: 'sep-rows' });
    box.append(rows);
    for (const row of view.rows) {
      const line = h('div', { class: 'sep-row' });
      row.forEach((i, j) => {
        const n = view.nodes[i];
        line.append(this.drawNode(n, i, view.nodes));
        const nextIdx = row[j + 1];
        const ptr = n.end ?? n.fields.find((f) => f.f === 'next') ?? (n.fields.length === 1 ? n.fields[0] : undefined);
        if (nextIdx !== undefined) line.append(h('span', { class: 'sep-arrow' }, '→'));
        else if (ptr && ptr.to === 'null') line.append(h('span', { class: 'sep-arrow' }, '→'), h('span', { class: 'sep-null' }, 'null'));
      });
      rows.append(line);
    }
    if (view.dangling.length) box.append(h('div', { class: 'small muted' }, view.dangling.map((d) => `${d.name} = ${d.text}`).join(', ')));
    if (view.pure.length) box.append(h('div', { class: 'small' }, h('span', { class: 'muted' }, 'pure facts: '), h('code', {}, view.pure.join(' * '))));
    return box;
  }

  private drawNode(n: HeapNode, i: number, all: HeapNode[]): HTMLElement {
    const cls = `sep-node c${i % 5}${n.atom.k === 'lseg' ? ' seg' : ''}${n.frame ? ' frame' : ''}`;
    const names = h('div', { class: 'sep-names' }, n.names.length ? n.names.join(', ') : n.label);
    const node = h('div', { class: cls, title: printAtom(n.atom) + (n.frame ? ' (frame)' : '') }, names);
    if (n.atom.k === 'lseg') {
      node.append(h('div', { class: 'sep-seg' }, n.end?.to === 'null' ? 'list ⋯' : `lseg ⋯ to ${n.end?.text}`));
    } else {
      const tbl = h('table', {});
      for (const f of n.fields) {
        const target = typeof f.to === 'number' ? all[f.to] : undefined;
        const val = target ? `• ${target.names[0] ?? target.label}` : f.text;
        tbl.append(f.f ? h('tr', {}, h('td', { class: 'f' }, f.f), h('td', {}, val)) : h('tr', {}, h('td', {}, val)));
      }
      node.append(tbl);
    }
    if (n.frame) node.append(h('div', { class: 'sep-tag' }, 'frame'));
    return node;
  }
}

customElements.define('tt-seplab', SepLab);
