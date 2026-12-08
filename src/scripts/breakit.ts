// "Break it": turn on a wrong typing or evaluation rule, then find a well-typed
// program that goes wrong, or let the computer search for one.

import katex from 'katex';
import { BUGS, type Bug, NO_BUGS, SUB_BUGS } from '../lib/bugs';
import { tryParse } from '../lib/parser';
import { print, printMarked, printStore, printType } from '../lib/print';
import { type Audit, audit, search } from '../lib/soundness';
import type { Level, Term } from '../lib/syntax';
import { h } from './dom';
import { createEditor } from './editor';

const START = '-- Write a program that the modified checker accepts,\n-- but that gets stuck or changes type when it runs.\nsucc (pred 2)\n';
const START_SUB = '-- Write a program that the modified rules accept,\n-- but that gets stuck, or breaks the types of its terms or its store, when it runs.\nlet getx = \\p:{x: Nat}. p.x\ngetx {x = 1, y = 2}\n';
const KIND_LABEL: Record<Bug['kind'], string> = { typing: 'A wrong typing rule', evaluation: 'A wrong evaluation rule', subtyping: 'A wrong subtyping rule' };
const SEARCH_CHUNKS = 12, CHUNK = 250;

function termWithMark(t: Term, path: number[] | undefined, cls: string): HTMLElement {
  if (!path) return h('div', { class: 'term' }, print(t));
  const m = printMarked(t, path);
  if (m.start < 0) return h('div', { class: 'term' }, m.text);
  return h('div', { class: 'term' }, m.text.slice(0, m.start), h('span', { class: cls }, m.text.slice(m.start, m.end)), m.text.slice(m.end));
}

class BreakIt extends HTMLElement {
  /** `data` (chapter 4) or `sub` (chapter 13): the language, and which rules can be broken. */
  private level: Level = 'data';
  private bugs: Bug[] = BUGS;
  private bug: Bug = BUGS[0];
  private solved = new Set<string>();
  /** Bugs whose answer was shown: finding the counterexample then doesn't count. */
  private revealed = new Set<string>();
  private editor!: ReturnType<typeof createEditor>;
  private select!: HTMLSelectElement;
  private card!: HTMLElement;
  private verdict!: HTMLElement;
  private extra!: HTMLElement;
  private score!: HTMLElement;
  private timer: number | undefined;
  private searching = 0;

  connectedCallback() {
    if (this.editor) return;
    this.level = this.dataset.level === 'sub' ? 'sub' : 'data';
    this.bugs = this.level === 'sub' ? SUB_BUGS : BUGS;
    this.bug = this.bugs[0];
    this.select = h('select', { 'aria-label': 'Which rule to break' });
    for (const kind of ['subtyping', 'typing', 'evaluation'] as const) {
      const bs = this.bugs.filter((b) => b.kind === kind);
      if (!bs.length) continue;
      const g = h('optgroup', { label: KIND_LABEL[kind] });
      for (const b of bs) g.append(h('option', { value: b.id }, `${b.rule}: ${b.description}`));
      this.select.append(g);
    }
    this.select.addEventListener('change', () => { this.bug = this.bugs.find((b) => b.id === this.select.value)!; this.searching++; this.refresh(); });
    this.score = h('span', { class: 'score' });
    this.card = h('div', { class: 'rulecard' });
    const editorBox = h('div', { class: 'editor' });
    this.verdict = h('div', { class: 'verdict' });
    this.extra = h('div', {});

    const searchBtn = h('button', { title: 'Generate random programs and test them' }, 'Search for me');
    searchBtn.addEventListener('click', () => this.search());
    const safeBtn = h('button', {}, 'I think it’s still safe');
    safeBtn.addEventListener('click', () => this.claimSafe());
    const answerBtn = h('button', {}, 'Show the answer');
    answerBtn.addEventListener('click', () => this.reveal());
    // random search only knows how to generate programs of the chapter 4 language
    const actions = h('div', { class: 'actions' }, ...(this.level === 'data' ? [searchBtn] : []), safeBtn, answerBtn);

    this.replaceChildren(
      h('div', { class: 'toolbar' }, h('label', {}, 'Break ', this.select), this.score),
      this.card, editorBox,
      h('div', { class: 'panel' }, this.verdict, actions, this.extra));
    this.editor = createEditor(editorBox, this.level === 'sub' ? START_SUB : START, () => {
      clearTimeout(this.timer);
      this.timer = window.setTimeout(() => this.check(), 350);
    }, { level: this.level });
    this.refresh();
  }

  private refresh() {
    const b = this.bug;
    this.card.replaceChildren(
      h('div', { class: 'kind' }, `modified ${b.kind} rule · ${b.rule}`),
      h('div', { class: 'tex' }),
      h('p', { class: 'desc' }, b.description));
    (this.card.children[1] as HTMLElement).innerHTML = katex.renderToString(b.tex, { throwOnError: false, displayMode: true });
    this.extra.replaceChildren();
    this.updateScore();
    this.check();
  }

  private updateScore() {
    const unsafe = this.bugs.filter((b) => !b.safe).length;
    const broken = this.bugs.filter((b) => !b.safe && this.solved.has(b.id)).length;
    this.score.textContent = `broken: ${broken} / ${unsafe}`;
    for (const o of this.select.querySelectorAll('option')) {
      const b = this.bugs.find((b) => b.id === o.value)!;
      o.textContent = `${this.solved.has(b.id) ? '✓ ' : ''}${b.rule}: ${b.description}`;
    }
  }

  private check() {
    const res = tryParse(this.editor.getDoc(), this.level);
    this.verdict.replaceChildren();
    if (!res.ok) {
      this.verdict.append(h('p', { class: 'bad' }, `Syntax error on line ${res.error.line}: ${res.error.message}`));
      return;
    }
    const bugs = new Set([this.bug.id]);
    const a = audit(res.program, bugs, undefined, this.level);
    const real = audit(res.program, NO_BUGS, undefined, this.level);
    this.verdict.append(...this.describe(a, real));
    if ((a.verdict === 'preservation' || a.verdict === 'progress') && !this.solved.has(this.bug.id) && !this.revealed.has(this.bug.id)) {
      this.solved.add(this.bug.id);
      this.updateScore();
    }
  }

  private describe(a: Audit, real: Audit): HTMLElement[] {
    const out: HTMLElement[] = [];
    const realNote = () => h('p', { class: 'hint' }, real.verdict === 'ill-typed'
      ? `With the correct rules, the checker rejects it: ${real.error}.`
      : 'With the correct rules, it is well typed too, and safe.');
    switch (a.verdict) {
      case 'ill-typed':
        out.push(h('p', {}, h('span', { class: 'bad' }, 'Rejected: '), `${a.error}.`),
          h('p', { class: 'hint' }, 'Safety only makes promises about programs the checker accepts. Find one it accepts.'));
        break;
      case 'safe':
        out.push(h('p', {}, h('span', { class: 'good' }, 'Accepted '), 'with type ', h('code', {}, printType(a.type!)),
          `, and it runs to the value ${print(a.run!.final)} in ${a.run!.steps.length} step${a.run!.steps.length === 1 ? '' : 's'}, keeping its type. No harm done.`));
        break;
      case 'unknown':
        out.push(h('p', {}, 'Accepted with type ', h('code', {}, printType(a.type!)), ', but it didn’t finish within the step limit. Nothing went wrong so far.'));
        break;
      case 'preservation': {
        const k = a.brokenAt!, s = a.run!.steps[k - 1];
        const U = a.types[k];
        if (a.storeError?.at === k) {
          // chapter 13: the term is fine, but the store no longer matches its typing
          out.push(h('p', { class: 'win' }, '💥 Preservation is broken: the store is ill typed.'),
            h('p', {}, 'The program is accepted with type ', h('code', {}, printType(a.type!)), `, but step ${k} (${s.rules[s.rules.length - 1]})`),
            termWithMark(s.before, s.path, 'redex'),
            h('p', {}, `leaves a store where ${a.storeError.message}: `, h('code', {}, printStore(s.store ?? []))));
          if (a.run!.outcome === 'stuck') out.push(h('p', {}, 'Later, the run gets stuck at ', h('code', {}, print(a.run!.final)), '.'));
          out.push(realNote());
          break;
        }
        out.push(h('p', { class: 'win' }, '💥 Preservation is broken.'),
          h('p', {}, 'The program is accepted with type ', h('code', {}, printType(a.type!)), `, but step ${k} (${s.rules[s.rules.length - 1]}) turns`),
          termWithMark(s.before, s.path, 'redex'),
          h('p', {}, 'into a term ', U ? h('span', {}, 'of type ', h('code', {}, printType(U)), this.level === 'sub' ? ', which is not a subtype of it' : '') : h('span', {}, 'that has no type at all'), ':'),
          termWithMark(s.after, undefined, ''));
        if (a.run!.outcome === 'stuck') out.push(h('p', {}, 'From there, the run gets stuck at ', h('code', {}, print(a.run!.final)), '.'));
        out.push(realNote());
        break;
      }
      case 'progress':
        out.push(h('p', { class: 'win' }, '💥 Progress is broken.'),
          h('p', {}, 'The program is accepted with type ', h('code', {}, printType(a.type!)), ', every step keeps that type, and yet it ends stuck:'),
          termWithMark(a.run!.final, a.run!.stuckAt, 'stuck'), realNote());
        break;
    }
    return out;
  }

  private search() {
    const id = ++this.searching;
    const bug = this.bug;
    const status = h('p', { class: 'hint' }, 'Searching…');
    this.extra.replaceChildren(status);
    let tried = 0, typed = 0, chunk = 0;
    const work = () => {
      if (id !== this.searching) return;
      const r = search(new Set([bug.id]), { seed: 1000 * chunk + 17, tries: CHUNK });
      tried += r.tried; typed += r.wellTyped; chunk++;
      if (r.found) {
        const t = r.found;
        const load = h('button', { class: 'linkish' }, 'put it in the editor');
        load.addEventListener('click', () => { this.editor.setDoc(print(t, { ascii: true }) + '\n'); this.check(); });
        this.extra.replaceChildren(h('p', { class: 'found' }, `Found one after ${tried.toLocaleString('en')} random programs (${typed.toLocaleString('en')} accepted by the checker), shrunk to: `,
          h('code', {}, print(t)), ' ', load));
        return;
      }
      if (chunk >= SEARCH_CHUNKS) {
        status.textContent = `No counterexample among ${tried.toLocaleString('en')} random programs (${typed.toLocaleString('en')} accepted by the checker). That’s evidence, not a proof.`;
        return;
      }
      status.textContent = `Searching… ${tried.toLocaleString('en')} programs tried, ${typed.toLocaleString('en')} well typed.`;
      window.setTimeout(work, 0);
    };
    window.setTimeout(work, 0);
  }

  private claimSafe() {
    this.searching++;
    const b = this.bug;
    this.extra.replaceChildren(b.safe
      ? h('div', { class: 'reveal' }, h('p', { class: 'win' }, 'Right: this one is harmless.'), h('p', {}, b.explanation))
      : h('div', { class: 'reveal' }, h('p', { class: 'bad' }, `Not quite: some well-typed program goes wrong with this rule. Keep looking${this.level === 'data' ? ', or press “Search for me”' : ''}.`)));
    if (b.safe && !this.solved.has(b.id)) { this.solved.add(b.id); this.updateScore(); }
  }

  private reveal() {
    this.searching++;
    const b = this.bug;
    this.revealed.add(b.id);
    const box = h('div', { class: 'reveal' });
    if (b.safe) box.append(h('p', {}, h('strong', {}, 'This rule is still safe. '), b.explanation));
    else {
      const load = h('button', { class: 'linkish' }, 'put it in the editor');
      load.addEventListener('click', () => { this.editor.setDoc(b.counterexample! + '\n'); this.check(); });
      box.append(h('p', {}, h('strong', {}, `It breaks ${b.breaks}. `), 'For example: ', h('code', {}, b.counterexample!), ' ', load), h('p', {}, b.explanation));
    }
    this.extra.replaceChildren(box);
  }
}

customElements.define('tt-breakit', BreakIt);
