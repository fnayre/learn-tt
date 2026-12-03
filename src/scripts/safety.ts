// The safety grid: programs sorted by "does it go wrong?" × "does the type checker accept it?".
// The cell "accepted, yet goes wrong" stays empty: that is soundness.

import { run } from '../lib/eval';
import { SAFETY_PROGRAMS } from '../lib/examples';
import { ParseError, parseTerm } from '../lib/parser';
import { print, printType } from '../lib/print';
import { type Term, subtermAt } from '../lib/syntax';
import { derive, firstError } from '../lib/typecheck';
import { h } from './dom';

interface Entry { src: string; term: Term; wrong: boolean; accepted: boolean; detail: string; typeText: string; placed: boolean }

function analyze(src: string): Entry {
  const term = parseTerm(src, 'arith');
  const r = run(term, 'cbv');
  const d = derive(term);
  const wrong = r.outcome === 'stuck';
  const detail = wrong
    ? `goes wrong after ${r.steps.length} step${r.steps.length === 1 ? '' : 's'}: stuck at ${print(subtermAt(r.final, r.stuckAt ?? []))}`
    : `evaluates to ${print(r.final)} in ${r.steps.length} step${r.steps.length === 1 ? '' : 's'}`;
  const typeText = d.type ? `well typed: ${printType(d.type)}` : `rejected: ${firstError(d)?.error ?? 'type error'}`;
  return { src, term, wrong, accepted: !!d.type, detail, typeText, placed: false };
}

const CELLS = [
  { wrong: false, accepted: true, title: 'Accepted, runs fine', note: 'what type checkers are for' },
  { wrong: false, accepted: false, title: 'Rejected, runs fine', note: 'false alarms: the price of checking without running' },
  { wrong: true, accepted: true, title: 'Accepted, goes wrong', note: 'always empty: this is soundness' },
  { wrong: true, accepted: false, title: 'Rejected, goes wrong', note: 'errors caught before running' },
];

class SafetyGrid extends HTMLElement {
  private entries: Entry[] = [];
  private selected: Entry | null = null;

  connectedCallback() {
    if (this.entries.length) return;
    const srcs = this.dataset.programs?.split('|') ?? SAFETY_PROGRAMS;
    this.entries = srcs.map(analyze);
    this.render();
  }

  private render() {
    const tray = h('div', { class: 'tray' });
    const unplaced = this.entries.filter((e) => !e.placed);
    for (const e of unplaced) tray.append(this.chip(e));
    const sortAll = h('button', {}, 'Sort them all');
    sortAll.disabled = unplaced.length === 0;
    sortAll.addEventListener('click', () => { for (const e of this.entries) e.placed = true; this.render(); });

    const grid = h('div', { class: 'grid' },
      h('div', {}), h('div', { class: 'colhead' }, 'Type checker accepts'), h('div', { class: 'colhead' }, 'Type checker rejects'));
    for (const wrong of [false, true]) {
      grid.append(h('div', { class: 'rowhead' }, wrong ? 'Goes wrong' : 'Runs to a value'));
      for (const accepted of [true, false]) {
        const cell = CELLS.find((c) => c.wrong === wrong && c.accepted === accepted)!;
        const box = h('div', { class: `cell ${wrong && accepted ? 'impossible' : ''} ${!wrong && accepted ? 'safe' : ''} ${!wrong && !accepted ? 'alarm' : ''} ${wrong && !accepted ? 'caught' : ''}` },
          h('div', { class: 'cell-title' }, cell.title), h('div', { class: 'cell-note' }, cell.note));
        const chips = h('div', { class: 'chips' });
        for (const e of this.entries.filter((e) => e.placed && e.wrong === wrong && e.accepted === accepted)) chips.append(this.chip(e));
        box.append(chips);
        grid.append(box);
      }
    }

    const input = h('input', { type: 'text', placeholder: 'succ (if true then 0 else 1)', 'aria-label': 'Your own program', size: '34' });
    const add = h('button', {}, 'Add');
    const err = h('span', { class: 'bad small' });
    const doAdd = () => {
      try {
        const e = analyze(input.value);
        e.placed = true;
        this.entries.push(e);
        this.selected = e;
        this.render();
      } catch (x) {
        if (x instanceof ParseError) err.textContent = x.message; else throw x;
      }
    };
    add.addEventListener('click', doAdd);
    input.addEventListener('keydown', (ev) => { if (ev.key === 'Enter') doAdd(); });

    const detail = h('div', { class: 'detail' });
    if (this.selected) {
      const e = this.selected;
      detail.append(h('code', {}, e.src), h('div', { class: e.wrong ? 'bad' : 'good' }, '▸ ', e.detail), h('div', { class: e.accepted ? 'good' : 'bad' }, '▸ ', e.typeText));
    } else {
      detail.append(h('span', { class: 'hint' }, 'Guess where each program goes, then click it to see.'));
    }

    this.replaceChildren(
      h('div', { class: 'toolbar' }, h('strong', {}, 'Programs to sort'), sortAll),
      h('div', { class: 'panel' }, unplaced.length ? tray : h('p', { class: 'hint' }, 'All sorted. Try to put a program of your own in the empty cell.'), detail, grid,
        h('div', { class: 'add' }, 'Your own program: ', input, ' ', add, ' ', err)),
    );
  }

  private chip(e: Entry): HTMLElement {
    const b = h('button', { class: `chip ${e === this.selected ? 'sel' : ''}` }, e.src);
    b.addEventListener('click', () => { e.placed = true; this.selected = e; this.render(); });
    return b;
  }
}

customElements.define('tt-safety', SafetyGrid);
