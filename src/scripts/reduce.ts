// "Any order": reduce a well-typed term by clicking any redex, anywhere, and try to
// make it run forever. Shows Turing's measure (maximal degree, how many redexes have it).

import { EXAMPLES, exampleById } from '../lib/examples';
import { type Measure, type Redex, contract, explore, inlineDefs, measure, measureLess, redexes, turingChoice } from '../lib/normalize';
import { tryParse } from '../lib/parser';
import { type Segment, print, printSegments, printType } from '../lib/print';
import type { Term } from '../lib/syntax';
import { firstError, derive } from '../lib/typecheck';
import { h } from './dom';
import { createEditor } from './editor';

const MAX_SIZE = 2500;

interface State { term: Term; redexes: Redex[]; measure: Measure; via?: Redex }

const mstr = (m: Measure) => `(${m.degree}, ${m.count})`;

class Reduce extends HTMLElement {
  private editor!: ReturnType<typeof createEditor>;
  private select!: HTMLSelectElement;
  private history: State[] = [];
  private error: string | null = null;
  private status!: HTMLElement;
  private termBox!: HTMLElement;
  private msg!: HTMLElement;
  private log!: HTMLElement;
  private extra!: HTMLElement;
  private buttons: HTMLButtonElement[] = [];
  private timer: number | undefined;
  private auto = 0;

  connectedCallback() {
    if (this.editor) return;
    const ids = this.dataset.examples?.split(',') ?? EXAMPLES.filter((e) => e.id.startsWith('nm-')).map((e) => e.id);
    const first = exampleById(this.dataset.example ?? '') ?? exampleById(ids[0])!;
    this.select = h('select', { 'aria-label': 'Example' });
    for (const id of ids) this.select.append(h('option', { value: id }, exampleById(id)!.title));
    this.select.value = first.id;
    this.select.addEventListener('change', () => { this.editor.setDoc(exampleById(this.select.value)!.source); this.load(); });

    const btn = (label: string, title: string, f: () => void) => {
      const b = h('button', { title }, label);
      b.addEventListener('click', f);
      this.buttons.push(b);
      return b;
    };
    const controls = h('div', { class: 'controls' },
      btn('↶ Undo', 'Undo the last step', () => { this.auto++; if (this.history.length > 1) this.history.pop(); this.msg.replaceChildren(); this.render(); }),
      btn('⟲ Restart', 'Back to the start', () => { this.auto++; this.history.length = 1; this.msg.replaceChildren(); this.render(); }),
      btn("Turing's choice", 'Reduce the rightmost redex of maximal degree', () => { const r = turingChoice(this.cur.redexes); if (r) this.reduce(r); }),
      btn('Random', 'Reduce a redex chosen at random', () => { const rs = this.cur.redexes; if (rs.length) this.reduce(rs[Math.floor(Math.random() * rs.length)]); }),
      btn('Run to the end', "Keep making Turing's choice until no redex is left", () => this.runAll()),
      btn('Explore every order', 'Try every possible sequence of choices', () => this.exploreAll()));

    const editorBox = h('div', { class: 'editor' });
    this.status = h('div', { class: 'measures' });
    this.termBox = h('div', { class: 'term rterm' });
    this.msg = h('div', { class: 'msg' });
    this.extra = h('div', { class: 'extra' });
    this.log = h('ol', { class: 'rlog', start: '1' });
    this.termBox.addEventListener('mouseover', (e) => {
      this.termBox.querySelectorAll('.hot').forEach((x) => x.classList.remove('hot'));
      (e.target as HTMLElement).closest('.rdx')?.classList.add('hot');
    });
    this.termBox.addEventListener('mouseleave', () => this.termBox.querySelectorAll('.hot').forEach((x) => x.classList.remove('hot')));

    this.replaceChildren(
      h('div', { class: 'toolbar' }, this.select, h('span', { class: 'hint' }, 'Click any underlined redex to reduce it.')),
      editorBox, controls,
      h('div', { class: 'panel' }, this.status, this.termBox, this.msg, this.extra,
        h('details', { class: 'logbox' }, h('summary', {}, 'History'), this.log)));
    this.editor = createEditor(editorBox, first.source, () => {
      clearTimeout(this.timer);
      this.timer = window.setTimeout(() => this.load(), 400);
    }, { level: 'stlc' });
    this.load();
  }

  private get cur(): State { return this.history[this.history.length - 1]; }

  private state(term: Term, via?: Redex): State {
    const rs = redexes(term);
    return { term, redexes: rs, measure: measure(term, rs), via };
  }

  private load() {
    this.auto++;
    this.history = [];
    this.msg.replaceChildren();
    this.extra.replaceChildren();
    const res = tryParse(this.editor.getDoc(), 'stlc');
    if (!res.ok) { this.error = `Syntax error on line ${res.error.line}: ${res.error.message}`; return this.render(); }
    const t = inlineDefs(res.program);
    if (!t) { this.error = 'End the program with an expression to reduce.'; return this.render(); }
    const d = derive(t);
    if (!d.type) { this.error = `This term is ill typed (${firstError(d)?.error}). The theorem of this chapter is about well-typed terms; try the untyped λ-calculus of chapter 2 for terms that run forever.`; return this.render(); }
    this.error = null;
    this.history = [this.state(t)];
    this.render();
  }

  private reduce(r: Redex) {
    const before = this.cur;
    const after = contract(before.term, r);
    const s = this.state(after, r);
    this.history.push(s);
    const parts: (Node | string)[] = [];
    if (r.rule === 'β') parts.push(`Reduced a β-redex of degree ${r.degree}. `);
    else parts.push(`Reduced a ${r.rule} redex. `);
    const m0 = before.measure, m1 = s.measure;
    if (measureLess(m1, m0)) parts.push(h('span', { class: 'good' }, `Turing's measure went down: ${mstr(m0)} → ${mstr(m1)}.`));
    else if (mstr(m0) === mstr(m1)) parts.push(h('span', { class: 'muted' }, `Turing's measure stayed at ${mstr(m1)}.`));
    else parts.push(h('span', { class: 'bad' }, `Turing's measure went up: ${mstr(m0)} → ${mstr(m1)}. A redex of maximal degree was copied.`));
    if (m1.size > m0.size) parts.push(` The term grew from ${m0.size} to ${m1.size} nodes.`);
    for (const rn of r.renamings) parts.push(h('span', { class: 'muted' }, ` (renamed ${rn.from} to ${rn.to})`));
    this.msg.replaceChildren(h('p', {}, ...parts));
    this.render();
  }

  private runAll() {
    const id = ++this.auto;
    const tick = () => {
      if (id !== this.auto) return;
      for (let k = 0; k < 5; k++) {
        const r = turingChoice(this.cur.redexes);
        if (!r || this.cur.measure.size > MAX_SIZE) return this.render();
        this.reduce(r);
      }
      window.setTimeout(tick, 30);
    };
    tick();
  }

  private exploreAll() {
    this.auto++;
    const e = explore(this.cur.term, 4000);
    const nf = e.normalForms.length === 1 ? h('code', {}, print(e.normalForms[0])) : null;
    this.extra.replaceChildren(h('div', { class: 'reveal' }, e.complete
      ? h('p', {}, `From here, ${e.states.toLocaleString('en')} different terms can be reached. Every order of reduction stops, after ${e.shortest} steps at least and ${e.longest} at most, and they all end at the same normal form${nf ? ': ' : '.'}`, nf ?? '')
      : h('p', {}, `More than ${e.states.toLocaleString('en')} different terms can be reached from here: too many to explore them all. Among those explored, every order that finished ended at ${e.normalForms.length === 1 ? 'the same normal form' : `${e.normalForms.length} normal forms`}.`)));
  }

  private render() {
    const busy = !this.history.length;
    for (const b of this.buttons) b.disabled = busy;
    this.log.replaceChildren();
    if (this.error || busy) {
      this.status.replaceChildren();
      this.termBox.replaceChildren(h('span', { class: 'bad' }, this.error ?? ''));
      return;
    }
    const s = this.cur, m = s.measure;
    const steps = this.history.length - 1;
    const done = s.redexes.length === 0;
    for (const b of this.buttons.slice(2, 5)) b.disabled = done || m.size > MAX_SIZE;
    this.buttons[0].disabled = this.buttons[1].disabled = steps === 0;
    this.status.replaceChildren(
      h('span', {}, h('strong', {}, `step ${steps}`)),
      h('span', {}, `size ${m.size}`),
      h('span', {}, `${s.redexes.length} redex${s.redexes.length === 1 ? '' : 'es'}`),
      h('span', { title: "The maximal degree of a β-redex, and how many β-redexes have it. Turing's choice always makes this pair smaller." }, `Turing's measure ${mstr(m)}`),
      h('span', { class: 'muted' }, `type ${printType(derive(this.history[0].term).type!)}`));

    if (m.size > MAX_SIZE) {
      this.termBox.replaceChildren(h('span', { class: 'muted' }, `The term has ${m.size} nodes: too big to show.`));
    } else {
      const build = (segs: Segment[]): (Node | string)[] => segs.map((g) => {
        if (typeof g === 'string') return g;
        const r = s.redexes[g.id];
        const el = h('span', { class: `rdx deg${Math.min(r.degree, 4)}`, title: r.rule === 'β' ? `β-redex of degree ${r.degree}: click to reduce` : `${r.rule}: click to reduce` }, ...build(g.parts));
        el.addEventListener('click', (e) => { e.stopPropagation(); this.auto++; this.reduce(r); });
        return el;
      });
      this.termBox.replaceChildren(...build(printSegments(s.term, s.redexes.map((r) => r.path))));
    }
    if (done) {
      this.msg.append(h('p', { class: 'good' }, `Normal form, after ${steps} step${steps === 1 ? '' : 's'}. No redex is left. Restart and try another order: it always ends, and always here.`));
    }
    for (const [i, st] of this.history.slice(1).entries()) {
      const r = st.via!;
      this.log.append(h('li', {}, `${r.rule}${r.rule === 'β' ? ` (degree ${r.degree})` : ''}: size ${st.measure.size}, measure ${mstr(st.measure)}`,
        measureLess(this.history[i].measure, st.measure) ? h('span', { class: 'bad' }, ' ↑') : ''));
    }
  }
}

customElements.define('tt-reduce', Reduce);
