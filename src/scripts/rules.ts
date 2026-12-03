// The rule game: prove a typing judgment by building its derivation from the goal up,
// picking one rule at a time.

import katex from 'katex';
import { type GameNode, type GameRule, GAME_RULES, applyRule, countOpen, hint, isComplete, openNode } from '../lib/builder';
import { RULE_PUZZLES } from '../lib/examples';
import { ParseError, parseTerm, parseType } from '../lib/parser';
import { print, printType } from '../lib/print';
import type { Type } from '../lib/syntax';
import { h } from './dom';
import { type ViewNode, judgment, renderTree } from './tree';

export const RULE_TEX: Record<GameRule, string> = {
  'T-True': String.raw`\dfrac{}{\Gamma \vdash \mathsf{true} : \mathsf{Bool}}`,
  'T-False': String.raw`\dfrac{}{\Gamma \vdash \mathsf{false} : \mathsf{Bool}}`,
  'T-Zero': String.raw`\dfrac{}{\Gamma \vdash 0 : \mathsf{Nat}}`,
  'T-Succ': String.raw`\dfrac{\Gamma \vdash t : \mathsf{Nat}}{\Gamma \vdash \mathsf{succ}\ t : \mathsf{Nat}}`,
  'T-Pred': String.raw`\dfrac{\Gamma \vdash t : \mathsf{Nat}}{\Gamma \vdash \mathsf{pred}\ t : \mathsf{Nat}}`,
  'T-IsZero': String.raw`\dfrac{\Gamma \vdash t : \mathsf{Nat}}{\Gamma \vdash \mathsf{iszero}\ t : \mathsf{Bool}}`,
  'T-If': String.raw`\dfrac{\Gamma \vdash t_1 : \mathsf{Bool} \quad \Gamma \vdash t_2 : T \quad \Gamma \vdash t_3 : T}{\Gamma \vdash \mathsf{if}\ t_1\ \mathsf{then}\ t_2\ \mathsf{else}\ t_3 : T}`,
  'T-Var': String.raw`\dfrac{x : T \in \Gamma}{\Gamma \vdash x : T}`,
  'T-Abs': String.raw`\dfrac{\Gamma, x : T_1 \vdash t : T_2}{\Gamma \vdash \lambda x{:}T_1.\, t : T_1 \to T_2}`,
  'T-App': String.raw`\dfrac{\Gamma \vdash t_1 : T_1 \to T_2 \quad \Gamma \vdash t_2 : T_1}{\Gamma \vdash t_1\ t_2 : T_2}`,
};

type Msg = { text: string; cls: 'good' | 'bad' | 'hint' } | null;

class RuleGame extends HTMLElement {
  private root!: GameNode;
  private selected: GameNode | null = null;
  private msg: Msg = null;
  private askArg = false;
  private puzzle = 0;
  private custom = { term: '\\x:Nat. \\y:Bool. if y then x else succ x', type: 'Nat -> Bool -> Nat' };

  connectedCallback() {
    if (this.root) return;
    this.load(0);
  }

  private load(i: number) {
    this.puzzle = i;
    const p = i < RULE_PUZZLES.length ? RULE_PUZZLES[i] : this.custom;
    try {
      this.root = openNode({ ctx: [], term: parseTerm(p.term, 'stlc'), type: parseType(p.type) });
      this.selected = this.root;
      this.msg = { text: 'Pick a rule whose conclusion matches the selected goal.', cls: 'hint' };
    } catch (e) {
      if (!(e instanceof ParseError)) throw e;
      this.msg = { text: `Syntax error: ${e.message}`, cls: 'bad' };
    }
    this.askArg = false;
    this.render();
  }

  private firstOpen(n: GameNode): GameNode | null {
    if (n.rule === null) return n;
    for (const c of n.children) { const o = this.firstOpen(c); if (o) return o; }
    return null;
  }

  private apply(rule: GameRule, argType?: Type) {
    const n = this.selected;
    if (!n || n.rule !== null) { this.msg = { text: 'Select an open goal first (the dashed boxes).', cls: 'hint' }; this.render(); return; }
    const r = applyRule(n.goal, rule, argType);
    if (!r.ok) {
      this.askArg = !!r.needsArgType;
      this.msg = { text: r.reason, cls: r.needsArgType ? 'hint' : 'bad' };
      this.render();
      return;
    }
    this.askArg = false;
    n.rule = rule;
    n.side = r.side;
    n.children = r.premises.map(openNode);
    this.selected = this.firstOpen(this.root);
    if (isComplete(this.root)) this.msg = { text: `∎ Derivation complete: ⊢ ${print(this.root.goal.term)} : ${printType(this.root.goal.type)} holds.`, cls: 'good' };
    else this.msg = { text: `${rule} applied. ${countOpen(this.root)} goal${countOpen(this.root) === 1 ? '' : 's'} left.`, cls: 'hint' };
    this.render();
  }

  private view(n: GameNode): ViewNode {
    return {
      conclusion: judgment(n.goal.ctx, n.goal.term, n.goal.type),
      rule: n.rule,
      side: n.side,
      premises: n.children.map((c) => this.view(c)),
      state: n === this.selected ? 'selected' : n.rule === null ? 'open' : 'ok',
      onClick: () => { this.selected = n; this.askArg = false; this.msg = null; this.render(); },
    };
  }

  private render() {
    const sel = h('select', { 'aria-label': 'Puzzle' });
    RULE_PUZZLES.forEach((p, i) => sel.append(h('option', { value: String(i) }, `Goal ${i + 1}: ${p.term.replace(/\\/g, 'λ')}`)));
    sel.append(h('option', { value: String(RULE_PUZZLES.length) }, 'Your own judgment…'));
    sel.value = String(this.puzzle);
    sel.addEventListener('change', () => this.load(Number(sel.value)));

    const toolbar = h('div', { class: 'toolbar' }, sel);
    const hintBtn = h('button', {}, 'Hint');
    hintBtn.addEventListener('click', () => {
      const n = this.selected;
      if (!n || n.rule !== null) { this.msg = { text: 'Select an open goal first.', cls: 'hint' }; this.render(); return; }
      const hh = hint(n.goal);
      let text = `The term is ${print(n.goal.term)}: only ${hh.rule} has a conclusion of that shape.`;
      if (hh.rule === 'T-App') text += hh.argType ? ` A type checker computes the argument's type: ${printType(hh.argType)}.` : ' But the argument has no type: this goal can\'t be proved.';
      this.msg = { text, cls: 'hint' };
      this.render();
    });
    const solveBtn = h('button', {}, 'Finish it for me');
    solveBtn.addEventListener('click', () => {
      const fill = (n: GameNode): boolean => {
        if (n.rule === null) {
          const hh = hint(n.goal);
          const r = applyRule(n.goal, hh.rule, hh.argType);
          if (!r.ok) { this.selected = n; this.msg = { text: `Stuck here: ${r.reason}`, cls: 'bad' }; return false; }
          n.rule = hh.rule; n.side = r.side; n.children = r.premises.map(openNode);
        }
        return n.children.every(fill);
      };
      if (fill(this.root)) { this.selected = null; this.msg = { text: '∎ Derivation complete.', cls: 'good' }; }
      this.render();
    });
    toolbar.append(hintBtn, solveBtn);

    const panel = h('div', { class: 'panel' });
    if (this.puzzle === RULE_PUZZLES.length) {
      const term = h('input', { type: 'text', value: this.custom.term, size: '36', 'aria-label': 'Term' });
      const type = h('input', { type: 'text', value: this.custom.type, size: '20', 'aria-label': 'Type' });
      const go = h('button', {}, 'Set goal');
      go.addEventListener('click', () => { this.custom = { term: term.value, type: type.value }; this.load(RULE_PUZZLES.length); });
      panel.append(h('div', { class: 'custom' }, '⊢ ', term, ' : ', type, ' ', go));
    }

    if (this.root) panel.append(h('div', { class: 'dt-scroll' }, renderTree(this.view(this.root))));

    const msg = h('div', { class: 'msg' });
    if (this.msg) msg.append(h('p', { class: this.msg.cls }, this.msg.text));
    if (this.askArg) {
      const input = h('input', { type: 'text', placeholder: 'Nat', size: '14', 'aria-label': 'Argument type T₁' });
      const ok = h('button', {}, 'Apply T-App');
      const go = () => {
        try { this.apply('T-App', parseType(input.value)); }
        catch (e) { if (e instanceof ParseError) { this.msg = { text: e.message, cls: 'bad' }; this.render(); } else throw e; }
      };
      ok.addEventListener('click', go);
      input.addEventListener('keydown', (ev) => { if (ev.key === 'Enter') go(); });
      msg.append(h('p', { class: 'argform' }, 'T₁ = ', input, ' ', ok));
      queueMicrotask(() => input.focus());
    }
    if (this.selected && this.selected.rule !== null) {
      const undo = h('button', {}, `Undo ${this.selected.rule} here`);
      const n = this.selected;
      undo.addEventListener('click', () => { n.rule = null; n.side = undefined; n.children = []; this.msg = null; this.render(); });
      msg.append(undo);
    }
    panel.append(msg);

    const palette = h('div', { class: 'palette' });
    for (const rule of GAME_RULES) {
      const b = h('button', { class: 'rule', title: `Apply ${rule}` });
      b.innerHTML = katex.renderToString(RULE_TEX[rule], { throwOnError: false });
      b.append(h('span', { class: 'rule-name' }, rule));
      b.addEventListener('click', () => this.apply(rule));
      palette.append(b);
    }
    panel.append(h('p', { class: 'hint' }, 'Rules: click one to apply it to the selected goal.'), palette);
    this.replaceChildren(toolbar, panel);
  }
}

customElements.define('tt-rules', RuleGame);
