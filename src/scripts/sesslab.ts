// The Lab of session types (chapter 27): an editor, each procedure checked against the protocols of
// its channel ends, a table of one procedure with the protocol left on each end after each
// statement, and a run of the program, one column per process.

import { SESS_EXAMPLES, sessExampleById, type SessExample } from '../lib/examples';
import { type Mode, type ProcResult, type RunResult, type SProgram, Env, SESSION_KEYWORDS, checkSessions, dual, printLinear, printSType, runSessions, tryParseSessions } from '../lib/sessions';
import { h } from './dom';
import { type Annotation, createEditor } from './editor';

type Tab = 'check' | 'steps' | 'run';
const TAB_NAMES: Record<Tab, string> = { check: 'Procedures', steps: 'Protocol steps', run: 'Run' };
const MODES: [Mode, string][] = [['sessions', 'session types'], ['tree', 'session types + tree check']];
const SPEC = { keywords: SESSION_KEYWORDS, isType: (w: string) => /^[A-Z]/.test(w) || w === 'end', lineComment: '//' };

class SessLab extends HTMLElement {
  private tabs: Tab[] = [];
  private tab: Tab = 'check';
  private mode: Mode = 'sessions';
  private examples: SessExample[] = [];
  private editor!: ReturnType<typeof createEditor>;
  private program: SProgram | null = null;
  private res: ProcResult[] = [];
  private run: RunResult | null = null;
  private procName = '';
  private timer: number | undefined;
  private tabBar!: HTMLElement;
  private modeSelect!: HTMLSelectElement;
  private controls!: HTMLElement;
  private panel!: HTMLElement;

  connectedCallback() {
    if (this.editor) return;
    this.tabs = (this.dataset.tabs?.split(',') as Tab[] | undefined) ?? ['check', 'steps', 'run'];
    this.tab = (this.dataset.tab as Tab) ?? this.tabs[0];
    this.mode = (this.dataset.mode as Mode) ?? 'sessions';
    const ids = this.dataset.examples?.split(',') ?? (this.dataset.example ? [this.dataset.example] : undefined);
    this.examples = ids ? ids.map((id) => sessExampleById(id)!).filter(Boolean) : SESS_EXAMPLES;
    const first = sessExampleById(this.dataset.example ?? '') ?? this.examples[0];
    this.procName = this.dataset.proc ?? first.proc ?? '';

    const select = h('select', { 'aria-label': 'Example' });
    for (const e of this.examples) select.append(h('option', { value: e.id }, e.title));
    if (this.examples.length < 2) select.hidden = true;
    select.value = first.id;
    select.addEventListener('change', () => {
      const e = sessExampleById(select.value)!;
      this.procName = e.proc ?? '';
      this.editor.setDoc(e.source);
      this.analyze();
    });
    this.modeSelect = h('select', { 'aria-label': 'What to check' }) as HTMLSelectElement;
    for (const [m, label] of MODES) this.modeSelect.append(h('option', { value: m }, label));
    this.modeSelect.value = this.mode;
    this.modeSelect.addEventListener('change', () => { this.mode = this.modeSelect.value as Mode; this.analyze(); });
    const toolbar = h('div', { class: 'toolbar' }, select, h('label', { class: 'corner-pick' }, 'Check with ', this.modeSelect));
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

  private analyze() {
    const parsed = tryParseSessions(this.editor.getDoc());
    this.run = null;
    if (!parsed.ok) {
      this.program = null;
      this.res = [];
      this.editor.decorate(new Map([[parsed.error.line, { text: parsed.error.message, cls: 'bad' }]]), new Map([[parsed.error.line, 'cm-line-error']]));
    } else {
      this.program = parsed.program;
      this.res = checkSessions(parsed.program, this.mode);
      const ann = new Map<number, Annotation>(), lines = new Map<number, string>();
      for (const r of this.res) {
        if (r.ok) { ann.set(r.proc.line, { text: `✓ ${r.proc.name}`, cls: 'good' }); continue; }
        for (const e of r.errors) {
          const prev = ann.get(e.line);
          ann.set(e.line, { text: prev && prev.cls === 'bad' ? `${prev.text} · ${e.message}` : e.message, cls: 'bad' });
          lines.set(e.line, 'cm-line-error');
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
    if (this.tab === 'check') this.renderCheck(); else if (this.tab === 'steps') this.renderSteps(); else this.renderRun();
  }

  // ---------- Procedures ----------

  private renderCheck() {
    const prog = this.program!;
    const bad = this.res.filter((r) => !r.ok).length;
    this.panel.append(h('p', { class: `status ${bad ? 'bad' : 'good'}` }, bad ? `${bad} of ${this.res.length} procedures rejected` : this.mode === 'tree' ? 'Every procedure follows its protocols, and the processes form a tree' : 'Every procedure follows its protocols'));
    if (prog.types.length) {
      const env = new Env(prog.types);
      const types = h('ul', { class: 'types-list' });
      for (const d of prog.types) {
        const li = h('li', {}, h('span', { class: 'ln' }, `line ${d.line}`), ' ', h('code', {}, `${d.name} = ${printSType(d.type)}`));
        li.append(h('div', { class: 'muted small' }, 'the other end, dual ', d.name, ': ', h('code', {}, printSType(dual(env.unfold(d.type))))));
        li.append(h('div', { class: 'muted small' }, 'in linear logic: ', h('code', {}, printLinear(d.type))));
        types.append(li);
      }
      this.panel.append(h('p', { class: 'hint' }, 'Protocols'), types);
    }
    const list = h('ul', { class: 'types-list sess-procs' });
    for (const r of this.res) {
      const li = h('li', {}, h('span', { class: 'ln' }, `line ${r.proc.line}`), ' ');
      li.append(r.ok ? h('span', { class: 'good' }, '✓ ') : h('span', { class: 'bad' }, '✗ '), h('code', {}, `${r.proc.name}(${r.proc.params.map((p) => `${p.name} : ${p.type.t === 'data' ? p.type.data : printSType(p.type.s)}`).join(', ')})`));
      if (this.tabs.includes('steps') && r.chans.length) {
        const b = h('button', { class: 'linkish' }, 'steps');
        b.addEventListener('click', () => { this.procName = r.proc.name; this.tab = 'steps'; this.render(); });
        li.append(' ', b);
      }
      for (const e of r.errors) li.append(h('div', { class: 'bad small' }, `line ${e.line}: ${e.message}`));
      list.append(li);
    }
    this.panel.append(list);
  }

  // ---------- Protocol steps ----------

  private renderSteps() {
    const procs = this.res.filter((r) => r.chans.length);
    if (!procs.length) { this.panel.append(h('p', { class: 'hint' }, 'No procedure here uses a channel.')); return; }
    const r = procs.find((p) => p.proc.name === this.procName) ?? procs.find((p) => !p.ok) ?? procs[0];
    this.procName = r.proc.name;
    const sel = h('select', { 'aria-label': 'Which procedure' }) as HTMLSelectElement;
    for (const p of procs) sel.append(h('option', { value: p.proc.name }, `${p.proc.name}${p.ok ? '' : ' ✗'}`));
    sel.value = r.proc.name;
    sel.addEventListener('change', () => { this.procName = sel.value; this.render(); });
    this.controls.append(h('label', {}, 'Steps of ', sel));
    this.panel.append(h('p', { class: `status ${r.ok ? 'good' : 'bad'}` }, r.ok ? `${r.proc.name} follows its protocols` : `${r.proc.name} is rejected`));
    const table = h('table', { class: 'own-timeline sess-steps' });
    const head = h('tr', {}, h('th', { class: 'ln' }, 'line'), h('th', {}, 'statement'));
    for (const c of r.chans) head.append(h('th', { title: `${c.name} starts at ${c.type}` }, h('code', {}, c.name)));
    table.append(h('thead', {}, head));
    const body = h('tbody', {});
    for (const row of r.rows) {
      const tr = h('tr', { class: row.errors.length ? 'err' : '' }, h('td', { class: 'ln' }, String(row.line)), h('td', { class: 'stmt' }, h('code', { style: `padding-left:${row.depth * 1.1}em` }, row.text)));
      for (const c of r.chans) {
        const st = row.chans.get(c.name);
        tr.append(h('td', { class: `sess-state ${st?.state ?? ''}` }, st ? (st.state === 'gone' ? st.text : h('code', {}, st.text)) : ''));
      }
      body.append(tr);
      for (const e of row.errors) body.append(h('tr', { class: 'err-msg' }, h('td', {}, ''), h('td', { colspan: String(1 + r.chans.length), class: 'bad small' }, `✗ ${e}`)));
    }
    table.append(body);
    this.panel.append(h('div', { class: 'cube-scroll' }, table));
    this.panel.append(h('p', { class: 'hint' }, 'One row per statement, with the protocol left on each channel end after it: each step uses up the front of the protocol. Highlighted: the ends the statement changed. An end that was closed or given to another procedure can\'t be used again, and every end must be gone by the last line.'));
  }

  // ---------- Run ----------

  private renderRun() {
    const r = this.run ??= runSessions(this.program!);
    const bad = this.res.filter((x) => !x.ok).length;
    this.panel.append(h('p', { class: `status ${r.outcome === 'done' && !r.leftovers.length ? 'good' : 'bad'}` }, r.message));
    for (const l of r.leftovers) this.panel.append(h('p', { class: 'bad small' }, l));
    if (bad) this.panel.append(h('p', { class: 'hint' }, `The checker rejects ${bad} procedure${bad === 1 ? '' : 's'} of this program; it runs anyway.`));
    if (!r.events.length) return;
    const table = h('table', { class: 'own-timeline sess-run' });
    const head = h('tr', {}, h('th', { class: 'ln' }, 'line'));
    for (const t of r.threads) head.append(h('th', {}, t));
    table.append(h('thead', {}, head));
    const body = h('tbody', {});
    for (const e of r.events) {
      const tr = h('tr', {}, h('td', { class: 'ln' }, String(e.line)));
      for (let i = 0; i < r.threads.length; i++) tr.append(h('td', { class: i === e.thread ? `sess-ev ${e.kind}` : '' }, i === e.thread ? e.text : ''));
      body.append(tr);
    }
    table.append(body);
    this.panel.append(h('div', { class: 'cube-scroll' }, table));
    if (r.links.length) {
      this.panel.append(h('p', { class: 'hint' }, 'Channels: ', r.links.map((l) => `${l.a}–${l.b} between ${r.threads[l.threadA]} and ${r.threads[l.threadB]}`).join('; '), '.'));
    }
    this.panel.append(h('p', { class: 'hint' }, 'One column per process, one row per event, in the order they happened. Messages wait in a queue at the receiving end until they are read. The scheduler is fixed: each process in turn does one thing, or skips its turn while it waits.'));
  }
}

customElements.define('tt-sesslab', SessLab);
