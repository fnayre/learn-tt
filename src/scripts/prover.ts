// The prover: prove a proposition one natural deduction rule at a time, and watch
// the proof term (a program with holes) being written as you go (chapter 6).

import { PROP_PUZZLES } from '../lib/examples';
import { ParseError, parseType } from '../lib/parser';
import { print, printProp } from '../lib/print';
import {
  type ProofNode, type TacticOption, applyTactic, autoProve, classicalHere, countermodel, hintFor, isComplete,
  namesIn, newProof, openGoals, proofTerm, provable, tacticsFor, undoTactic,
} from '../lib/prover';
import { v } from '../lib/syntax';
import { h } from './dom';
import { type ViewNode, judgment, renderTree } from './tree';

type Msg = { parts: (Node | string)[]; cls: 'good' | 'bad' | 'hint' } | null;

const provableHere = (n: ProofNode) => provable(n.ctx.map(([, T]) => T), n.goal);

class Prover extends HTMLElement {
  private root: ProofNode | null = null;
  private goal: ProofNode | null = null;
  private history: ProofNode[] = [];
  private msg: Msg = null;
  private puzzle = 0;
  private custom = '(A -> B) * (A -> C) -> A -> B * C';
  private showHyps = false;
  private hinted: string | null = null;
  private analysis: HTMLElement | null = null;
  private started = false;
  /** Chapter 7: offer reductio ad absurdum (written with callcc). */
  private classical = false;
  private classicalOption = false;

  connectedCallback() {
    if (this.started) return;
    this.started = true;
    this.classical = this.classicalOption = this.dataset.classical !== undefined;
    const start = Number(this.dataset.puzzle ?? 0);
    this.load(Number.isFinite(start) ? start : 0);
  }

  private load(i: number) {
    this.puzzle = i;
    this.msg = null;
    this.analysis = null;
    this.hinted = null;
    this.history = [];
    const src = i < PROP_PUZZLES.length ? PROP_PUZZLES[i].prop : this.custom;
    try {
      const P = parseType(src, 'logic');
      this.root = newProof(P);
      this.goal = this.root;
      this.msg = { parts: ['Prove the proposition at the bottom of the tree. Pick a rule below.'], cls: 'hint' };
    } catch (e) {
      if (!(e instanceof ParseError)) throw e;
      this.root = this.goal = null;
      this.msg = { parts: [`Syntax error: ${e.message}`], cls: 'bad' };
    }
    this.render();
  }

  private apply(o: TacticOption) {
    const n = this.goal;
    if (!n || !this.root) return;
    if (!applyTactic(n, o.tactic)) return;
    this.history.push(n);
    this.hinted = null;
    this.afterChange(`${o.rule}: ${o.label}.`);
  }

  private afterChange(what: string) {
    const root = this.root!;
    const open = openGoals(root);
    // the first open goal under the node just worked on, else the first one anywhere
    const last = this.history[this.history.length - 1];
    this.goal = (last && openGoals(last)[0]) ?? open[0] ?? null;
    if (!open.length) {
      this.msg = { parts: ['∎ Proved. The proof term has no holes left: it is a program of type ', h('code', {}, printProp(root.goal)), '.'], cls: 'good' };
    } else {
      const ok = (n: ProofNode) => this.classical ? classicalHere(n) : provableHere(n);
      const dead = last ? last.children.filter((c) => !ok(c)) : [];
      const parts: (Node | string)[] = [what, ` ${open.length} goal${open.length === 1 ? '' : 's'} left.`];
      if (dead.length && ok(root)) parts.push(h('span', { class: 'bad' }, ` Careful: ${dead.length === 1 ? 'a new goal' : 'some new goals'} can no longer be proved from ${dead.length === 1 ? 'its' : 'their'} hypotheses (${dead.map((d) => printProp(d.goal)).join(', ')}). Undo, and try another rule.`));
      this.msg = { parts, cls: dead.length && ok(root) ? 'bad' : 'hint' };
    }
    this.render();
  }

  private undo() {
    const n = this.history.pop();
    if (!n) return;
    undoTactic(n);
    this.goal = n;
    this.hinted = null;
    this.msg = { parts: ['Undone.'], cls: 'hint' };
    this.render();
  }

  private hint() {
    const n = this.goal;
    if (!n || !this.root) return;
    const o = hintFor(n, namesIn(this.root), this.classical);
    if (!o) {
      this.msg = { parts: [`This goal can’t be proved from these hypotheses: no sequence of rules gets there. ${this.history.length ? 'Undo some steps.' : ''}`], cls: 'bad' };
      this.hinted = null;
    } else {
      this.hinted = JSON.stringify(o.tactic);
      this.msg = { parts: ['Try ', h('strong', {}, o.rule), `: ${o.label}.`], cls: 'hint' };
    }
    this.render();
  }

  private finish() {
    const n = this.goal;
    if (!n || !this.root) return;
    if (autoProve(n, namesIn(this.root), 0, this.classical)) {
      this.history.push(n);
      this.afterChange('Finished this goal automatically.');
    } else {
      this.msg = { parts: ['The automatic prover found no proof of this goal from these hypotheses, and it never misses one: there is none.'], cls: 'bad' };
      this.render();
    }
  }

  /** Classical truth tables vs intuitionistic provability. */
  private analyze() {
    if (!this.root) return;
    const P = this.root.goal;
    const cm = countermodel(P);
    const intu = provable([], P);
    const box = h('div', { class: 'reveal' });
    const val = (m: Map<string, boolean>) => [...m].map(([x, b]) => `${x} = ${b ? 'true' : 'false'}`).join(', ');
    box.append(h('p', {}, h('strong', {}, 'Classically (truth tables): '), cm
      ? h('span', {}, 'not valid. It is false when ', h('code', {}, val(cm) || 'nothing at all'), '.')
      : h('span', { class: 'good' }, 'valid: true for every assignment of true and false to its variables.')));
    box.append(h('p', {}, h('strong', {}, 'Intuitionistically (programs): '), intu
      ? h('span', { class: 'good' }, 'provable. Some program has this type.')
      : h('span', { class: 'bad' }, 'not provable. No program has this type.')));
    if (this.classical) box.append(h('p', {}, cm ? 'So it has no proof, even with RAA.' : intu ? 'So it has a proof without RAA.' : 'With RAA (classical logic), it has a proof, and that proof uses callcc.'));
    else if (!cm && !intu) box.append(h('p', {}, 'This is the interesting case: a classical tautology with no constructive proof. A proof would be a program that works for every A, B…, without knowing which of them hold, and no such program exists.'));
    if (cm) box.append(h('p', { class: 'hint' }, 'A proposition that is false for some assignment has no proof in any sensible logic: the proof would turn into a proof of ⊥.'));
    this.analysis = box;
    this.render();
  }

  private view(n: ProofNode): ViewNode {
    const t = n.tactic;
    const leaf = t && (t.kind === 'exact' || t.kind === 'absurd');
    const rule = !t ? null : t.kind === 'exact' ? 'hyp' : t.kind === 'absurd' ? '⊥E' : ruleName(t.kind);
    const side = t && 'hyp' in t ? t.hyp : undefined;
    return {
      conclusion: judgment(this.showHyps ? n.ctx : [], v('_'), n.goal, { logic: true, showCtx: this.showHyps }),
      rule: rule && !leaf && side ? `${rule} ${side}` : rule,
      side: leaf ? side : undefined,
      premises: n.children.map((c) => this.view(c)),
      state: n === this.goal ? 'selected' : !t ? 'open' : 'ok',
      onClick: !t ? () => { this.goal = n; this.hinted = null; this.msg = null; this.render(); } : undefined,
    };
  }

  private termView(): HTMLElement {
    const root = this.root!;
    const holes = openGoals(root);
    const cur = this.goal ? holes.indexOf(this.goal) + 1 : 0;
    const text = print(proofTerm(root));
    const parts = text.split(/(\?\d+)/).map((s) => {
      const m = /^\?(\d+)$/.exec(s);
      if (!m) return s;
      const el = h('span', { class: Number(m[1]) === cur ? 'hole cur' : 'hole', title: 'a hole: a goal still to prove' }, s);
      el.addEventListener('click', () => { this.goal = holes[Number(m[1]) - 1]; this.hinted = null; this.render(); });
      return el;
    });
    return h('div', { class: 'term pterm' }, ...parts);
  }

  private goalView(n: ProofNode): HTMLElement {
    const opts = tacticsFor(n, namesIn(this.root!), this.classical);
    const btn = (o: TacticOption) => {
      const b = h('button', { class: JSON.stringify(o.tactic) === this.hinted ? 'tac hinted' : 'tac' }, h('span', { class: 'tac-rule' }, o.rule), ' ', o.label);
      b.addEventListener('click', () => this.apply(o));
      return b;
    };
    const box = h('div', { class: 'goalbox' });
    const hyps = h('div', { class: 'hyps' });
    const seen = new Set<string>();
    for (const [x, T] of [...n.ctx].reverse()) {
      if (seen.has(x)) continue; // shadowed
      seen.add(x);
      const mine = opts.filter((o) => 'hyp' in o.tactic && o.tactic.hyp === x);
      hyps.prepend(h('div', { class: 'hyp' }, h('div', { class: 'hyp-line' }, h('span', { class: 'hname' }, x), ' : ', h('span', { class: 'prop' }, printProp(T))),
        mine.length ? h('div', { class: 'tacs' }, ...mine.map(btn)) : ''));
    }
    if (!n.ctx.length) hyps.append(h('div', { class: 'hint' }, 'No hypotheses yet.'));
    const goalOpts = opts.filter((o) => !('hyp' in o.tactic));
    box.append(hyps, h('div', { class: 'turnstile' }),
      h('div', { class: 'goal-line' }, h('span', { class: 'prop' }, printProp(n.goal))),
      h('div', { class: 'tacs' }, ...goalOpts.map(btn)));
    return box;
  }

  private render() {
    const sel = h('select', { 'aria-label': 'Proposition' });
    const g1 = h('optgroup', { label: this.classicalOption ? 'Intuitionistic' : 'Provable' }), g2 = h('optgroup', { label: this.classicalOption ? 'Classical only' : 'True in classical logic…' });
    PROP_PUZZLES.forEach((p, i) => (p.classical ? g2 : g1).append(h('option', { value: String(i) }, `${printProp(parseType(p.prop, 'logic'))}   (${p.name})`)));
    sel.append(g1, g2, h('option', { value: String(PROP_PUZZLES.length) }, 'Your own proposition…'));
    sel.value = String(this.puzzle);
    sel.addEventListener('change', () => this.load(Number(sel.value)));

    const button = (label: string, title: string, f: () => void, disabled = false) => {
      const b = h('button', { title }, label);
      b.addEventListener('click', f);
      b.disabled = disabled;
      return b;
    };
    const done = !this.root || isComplete(this.root);
    const controls = h('div', { class: 'controls' },
      button('↶ Undo', 'Undo the last rule', () => this.undo(), !this.history.length),
      button('⟲ Restart', 'Start this proposition again', () => this.load(this.puzzle), !this.history.length),
      button('Hint', 'Which rule leads to a proof?', () => this.hint(), done),
      button('Finish this goal', 'Prove the selected goal automatically', () => this.finish(), done),
      button('Is it provable?', 'Truth tables, and intuitionistic provability', () => this.analyze(), !this.root));

    const panel = h('div', { class: 'panel' });
    if (this.puzzle === PROP_PUZZLES.length) {
      const input = h('input', { type: 'text', value: this.custom, size: '30', 'aria-label': 'Proposition', spellcheck: 'false' });
      const go = h('button', {}, 'Prove it');
      const set = () => { this.custom = input.value; this.load(PROP_PUZZLES.length); };
      go.addEventListener('click', set);
      input.addEventListener('keydown', (e) => { if (e.key === 'Enter') set(); });
      panel.append(h('div', { class: 'custom' }, input, ' ', go,
        h('div', { class: 'hint' }, 'Capitalized names are propositions. Write ∧ as * or /\\, ∨ as + or \\/, ¬ as ~, ⊥ as False, ⊤ as True.')));
    }
    if (this.root) {
      const showBox = h('input', { type: 'checkbox' }) as HTMLInputElement;
      showBox.checked = this.showHyps;
      showBox.addEventListener('change', () => { this.showHyps = showBox.checked; this.render(); });
      panel.append(
        h('div', { class: 'dt-scroll' }, renderTree(this.view(this.root))),
        h('label', { class: 'hint showhyps' }, showBox, ' show the hypotheses in the tree'));
      const msg = h('div', { class: 'msg' });
      if (this.msg) msg.append(h('p', { class: this.msg.cls }, ...this.msg.parts));
      panel.append(msg);
      if (this.goal && !this.goal.tactic) {
        const open = openGoals(this.root);
        panel.append(h('div', { class: 'goalhead' }, `Goal ${open.indexOf(this.goal) + 1} of ${open.length}`), this.goalView(this.goal));
      }
      panel.append(h('div', { class: 'termhead' }, 'The proof, as a program', h('span', { class: 'hint' }, isComplete(this.root) ? '' : ' (each ?n is a hole: a goal still open)')), this.termView());
    } else if (this.msg) {
      panel.append(h('p', { class: this.msg.cls }, ...this.msg.parts));
    }
    if (this.analysis) panel.append(this.analysis);
    const toolbar = h('div', { class: 'toolbar' }, sel);
    if (this.classicalOption) {
      const cb = h('input', { type: 'checkbox' }) as HTMLInputElement;
      cb.checked = this.classical;
      cb.addEventListener('change', () => { this.classical = cb.checked; this.hinted = null; this.analysis = null; this.render(); });
      toolbar.append(h('label', { class: 'classical', title: 'Allow reductio ad absurdum: to prove A, assume ¬A and derive ⊥' }, cb, ' classical logic (RAA)'));
    }
    this.replaceChildren(toolbar, controls, panel);
  }
}

function ruleName(kind: string): string {
  return ({ intro: '→I', split: '∧I', left: '∨I₁', right: '∨I₂', trivial: '⊤I', exfalso: '⊥E', raa: 'RAA', apply: '→E', have: '→E', destruct: '∧E', cases: '∨E' } as Record<string, string>)[kind] ?? kind;
}

customElements.define('tt-prover', Prover);
