// The Lab of the ownership language (chapter 24): an editor, each function checked by the borrow
// checker, and a timeline of one function: each statement, what it does (borrows, moves, drops),
// the state of each variable after it, and the rows where each loan is live (its region).

import { OWN_EXAMPLES, ownExampleById, type OwnExample } from '../lib/examples';
import { type FnResult, type OProgram, OWN_KEYWORDS, checkOwn, printSignature, printType, tryParseOwn } from '../lib/ownership';
import { h } from './dom';
import { type Annotation, createEditor } from './editor';

type Tab = 'check' | 'timeline';
const TAB_NAMES: Record<Tab, string> = { check: 'Functions', timeline: 'Timeline' };
const SPEC = { keywords: OWN_KEYWORDS, isType: (w: string) => /^[A-Z]/.test(w), lineComment: '//', lifetimes: true };

class OwnLab extends HTMLElement {
  private tabs: Tab[] = [];
  private tab: Tab = 'check';
  private examples: OwnExample[] = [];
  private editor!: ReturnType<typeof createEditor>;
  private program: OProgram | null = null;
  private res: FnResult[] = [];
  private fnName = '';
  private timer: number | undefined;
  private tabBar!: HTMLElement;
  private controls!: HTMLElement;
  private panel!: HTMLElement;

  connectedCallback() {
    if (this.editor) return;
    this.tabs = (this.dataset.tabs?.split(',') as Tab[] | undefined) ?? ['check', 'timeline'];
    this.tab = (this.dataset.tab as Tab) ?? this.tabs[0];
    const ids = this.dataset.examples?.split(',') ?? (this.dataset.example ? [this.dataset.example] : undefined);
    this.examples = ids ? ids.map((id) => ownExampleById(id)!).filter(Boolean) : OWN_EXAMPLES;
    const first = ownExampleById(this.dataset.example ?? '') ?? this.examples[0];
    this.fnName = this.dataset.fn ?? first.fn ?? '';

    const select = h('select', { 'aria-label': 'Example' });
    for (const e of this.examples) select.append(h('option', { value: e.id }, e.title));
    if (this.examples.length < 2) select.hidden = true;
    select.value = first.id;
    select.addEventListener('change', () => {
      const e = ownExampleById(select.value)!;
      this.fnName = e.fn ?? '';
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
      this.timer = window.setTimeout(() => this.analyze(), 350);
    }, { spec: SPEC });
    this.analyze();
  }

  private analyze() {
    const parsed = tryParseOwn(this.editor.getDoc());
    if (!parsed.ok) {
      this.program = null;
      this.res = [];
      this.editor.decorate(new Map([[parsed.error.line, { text: parsed.error.message, cls: 'bad' }]]), new Map([[parsed.error.line, 'cm-line-error']]));
    } else {
      this.program = parsed.program;
      this.res = checkOwn(parsed.program);
      const ann = new Map<number, Annotation>(), lines = new Map<number, string>();
      for (const r of this.res) {
        if (r.ok) { if (!r.extern) ann.set(r.fn.line, { text: `✓ ${r.fn.name}`, cls: 'good' }); continue; }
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
    if (this.tab === 'check') this.renderCheck(); else this.renderTimeline();
  }

  // ---------- Functions ----------

  private renderCheck() {
    const bodies = this.res.filter((r) => !r.extern);
    const ok = this.res.every((r) => r.ok);
    this.panel.append(h('p', { class: `status ${ok ? 'good' : 'bad'}` }, ok ? 'Every function passes the borrow checker' : `${this.res.filter((r) => !r.ok).length} of ${bodies.length || this.res.length} functions rejected`));
    const list = h('ul', { class: 'types-list own-fns' });
    for (const r of this.res) {
      const li = h('li', {}, h('span', { class: 'ln' }, `line ${r.fn.line}`), ' ');
      li.append(r.ok ? h('span', { class: 'good' }, '✓ ') : h('span', { class: 'bad' }, '✗ '), h('code', {}, printSignature(r.fn)));
      if (r.extern && r.ok) li.append(h('span', { class: 'muted' }, ' (extern: only its signature is known)'));
      if (!r.extern && this.tabs.includes('timeline') && r.rows.length) {
        const b = h('button', { class: 'linkish' }, 'timeline');
        b.addEventListener('click', () => { this.fnName = r.fn.name; this.tab = 'timeline'; this.render(); });
        li.append(' ', b);
      }
      if (r.sig.elided) li.append(h('div', { class: 'muted small' }, 'with its lifetimes: ', h('code', {}, r.sig.elided)));
      for (const e of r.errors) li.append(h('div', { class: 'bad small' }, `line ${e.line}: ${e.message}`));
      list.append(li);
    }
    this.panel.append(list);
  }

  // ---------- Timeline ----------

  private renderTimeline() {
    const fns = this.res.filter((r) => !r.extern);
    if (!fns.length) { this.panel.append(h('p', { class: 'hint' }, 'Only extern functions here: write a fn with a body to see its timeline.')); return; }
    const r = fns.find((f) => f.fn.name === this.fnName) ?? fns.find((f) => !f.ok && f.rows.length) ?? fns[0];
    this.fnName = r.fn.name;
    const sel = h('select', { 'aria-label': 'Which function' }) as HTMLSelectElement;
    for (const f of fns) sel.append(h('option', { value: f.fn.name }, `${f.fn.name}${f.ok ? '' : ' ✗'}`));
    sel.value = r.fn.name;
    sel.addEventListener('change', () => { this.fnName = sel.value; this.render(); });
    this.controls.append(h('label', {}, 'Timeline of ', sel));
    this.panel.append(h('p', { class: `status ${r.ok ? 'good' : 'bad'}` }, r.ok ? `${r.fn.name} passes the borrow checker` : `${r.fn.name} is rejected`));
    if (!r.rows.length) {
      for (const e of r.errors) this.panel.append(h('p', { class: 'bad' }, `line ${e.line}: ${e.message}`));
      this.panel.append(h('p', { class: 'hint' }, 'This error comes from the ordinary type checker, before borrow checking: there is no timeline.'));
      return;
    }
    const table = h('table', { class: 'own-timeline' });
    const head = h('tr', {}, h('th', { class: 'ln' }, 'line'), h('th', {}, 'statement'), h('th', {}, 'what happens'));
    for (const v of r.vars) head.append(h('th', { class: 'own-var', title: `${v.display} : ${printType(v.type)}` }, h('code', {}, v.display), h('span', { class: 'muted small' }, ` ${printType(v.type)}`)));
    for (const x of r.loans) head.append(h('th', { class: `own-loan${x.mut ? ' mut' : ''}`, title: `${x.name} = ${x.text}, line ${x.line}` }, x.name, h('div', { class: 'muted small' }, h('code', {}, x.text))));
    table.append(h('thead', {}, head));
    const body = h('tbody', {});
    const ncols = 3 + r.vars.length + r.loans.length;
    for (const rv of r.rows) {
      const tr = h('tr', { class: rv.errors.length ? 'err' : '' },
        h('td', { class: 'ln' }, String(rv.row.line)),
        h('td', { class: 'stmt' }, h('code', { style: `padding-left:${rv.row.depth * 1.1}em` }, rv.row.text)),
        h('td', { class: 'events small' }, rv.events.join(', ')));
      for (const v of r.vars) {
        const c = rv.vars.get(v.id);
        const cls = !c ? '' : c.text === 'moved' || c.text === 'maybe moved' ? 'moved' : c.text.startsWith('mut.') ? 'lent mut' : c.text.startsWith('borrowed') ? 'lent' : c.live ? '' : 'dead';
        tr.append(h('td', { class: `own-state ${cls}`, ...(c && !c.live ? { title: 'not used again: the loans it holds are no longer live because of it' } : {}) }, c?.text ?? ''));
      }
      for (const x of r.loans) {
        const on = rv.loans.has(x.name), bad = rv.errorLoans.has(x.name);
        tr.append(h('td', { class: `own-bar${on ? ' on' : ''}${x.mut ? ' mut' : ''}${bad ? ' bad' : ''}`, title: on ? `${x.name} is live here` : '' }, bad ? '✗' : ''));
      }
      body.append(tr);
      for (const e of rv.errors) body.append(h('tr', { class: 'err-msg' }, h('td', {}, ''), h('td', { colspan: String(ncols - 1), class: 'bad small' }, `✗ ${e}`)));
    }
    table.append(body);
    this.panel.append(h('div', { class: 'cube-scroll' }, table));
    this.panel.append(h('p', { class: 'hint' }, 'One row per statement, with the state of each variable after it. A reference shows the loans it holds (→ L1); it is greyed out once it is not used again. A loan\'s column is filled on the rows where it is live: from the borrow to the last use of a reference that holds it. That set of rows is the loan\'s region, its lifetime. Lifetimes like \'a are loans made by the caller.'));
  }
}

customElements.define('tt-ownlab', OwnLab);
