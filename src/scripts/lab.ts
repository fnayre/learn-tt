// The Lab: an editor for a program, and tabs to run it step by step, compare evaluation
// strategies, type-check it, and see its typing derivation.

import { deBruijn, readBack } from '../lib/church';
import { type Defs, type Run, type Strategy, STRATEGIES, isFull, run } from '../lib/eval';
import { EXAMPLES, exampleById, type Example } from '../lib/examples';
import { ParseError, type Program, parseType, tryParse } from '../lib/parser';
import { foldAliases, layout, print, printKind, printMarked, printProp, printStore, printType, itemDoc, printTypeMarked } from '../lib/print';
import { type SubDerivation, checkProgramSub, isSubtype, join, meet, subsumptions, subtype } from '../lib/subtype';
import { type TypeDef, type TypeStep, checkTypeDefs, defsMap, firstKindError, foldDefs, typeSteps } from '../lib/kinds';
import { audit } from '../lib/soundness';
import { inlineDefs, redexes } from '../lib/normalize';
import { derive } from '../lib/typecheck';
import { equiRec, equivalences, eraseFolds, mapAnnotations, unroll } from '../lib/recursive';
import { type CastInfo, annotationVerdicts, checkProgramBidi, elaborate, minimize, printProgram, siteText } from '../lib/bidi';
import { CpsError, cps, runnable, substType, withIdentity } from '../lib/cps';
import { type Constraint, type Constraints, type MLItem, type Solution, canonicalScheme, ftv, generate, globalSchemes, inferProgram, printScheme, solve, solvedType } from '../lib/infer';
import { type Level, type Path, type Term, type Type, Empty, erase, replaceAt, typeEq } from '../lib/syntax';
import { type ItemResult, checkProgram, firstError } from '../lib/typecheck';
import { EncodeError, encodeProgram, hasExists, observe, packageGroups } from '../lib/exists';
import { freeTheorem, inhabitants, printFormula, testTheorem, whichInhabitant } from '../lib/param';
import { fitColumns, h } from './dom';
import { type Annotation, createEditor } from './editor';
import { derivationView, kindingView, renderTree, stepView, subView } from './tree';

type Tab = 'run' | 'strategies' | 'types' | 'tree' | 'debruijn' | 'safety' | 'proof' | 'cps' | 'unify' | 'erase' | 'theorem' | 'inhabit' | 'encode' | 'observe' | 'kinds' | 'tysteps' | 'subtype' | 'equiv' | 'annots' | 'elab';
const TAB_NAMES: Record<Tab, string> = { run: 'Run', strategies: 'Strategies', types: 'Types', tree: 'Derivation', debruijn: 'de Bruijn', safety: 'Safety', proof: 'Normalize', cps: 'CPS', unify: 'Unify', erase: 'Erase', theorem: 'Free theorem', inhabit: 'Inhabitants', encode: 'Encode ∃', observe: 'Observe', kinds: 'Kinds', tysteps: 'Type steps', subtype: 'Subtyping', equiv: 'Equivalence', annots: 'Annotations', elab: 'Elaborate' };
const DEFAULT_TABS: Record<Level, Tab[]> = {
  arith: ['run', 'types', 'tree'], untyped: ['run', 'strategies'], stlc: ['run', 'types', 'tree'], data: ['run', 'types', 'tree', 'safety'],
  logic: ['types', 'tree', 'proof'], control: ['run', 'types', 'cps'], ml: ['types', 'unify', 'tree', 'run'],
  systemf: ['run', 'types', 'tree', 'erase'], fomega: ['run', 'types', 'tree', 'kinds'], sub: ['run', 'types', 'tree', 'subtype'], rec: ['run', 'types', 'tree', 'equiv'],
  bidi: ['types', 'tree', 'annots', 'elab', 'run'],
};

/** How each kind of detour looks in logic, for the Normalize tab. */
const DETOURS: Record<string, string> = {
  'β': 'an implication proved by →I and immediately used by →E. The proof of the premise is substituted for the hypothesis.',
  'E-PairBeta1': 'a conjunction proved by ∧I, of which ∧E₁ keeps only the left part.',
  'E-PairBeta2': 'a conjunction proved by ∧I, of which ∧E₂ keeps only the right part.',
  'E-CaseInl': 'a disjunction proved from its left side (∨I₁), then used by a case analysis (∨E): only the left case is needed.',
  'E-CaseInr': 'a disjunction proved from its right side (∨I₂), then used by a case analysis (∨E): only the right case is needed.',
  'E-LetV': 'a lemma, proved once and used by name. Its proof is copied where it is used.',
};
const PROOF_STEPS = 300;

/** What the canonical forms lemma says a value of each type looks like. */
const CANONICAL: Record<Type['tag'], string> = {
  Bool: 'true or false', Nat: 'a numeral', Unit: 'unit', Arrow: 'a λ-abstraction', Prod: 'a pair of values',
  Sum: 'inl or inr of a value', Record: 'a record of values', Forall: 'a type abstraction ΛX. t', Exists: 'a package {*T, v} as ∃X. U', Empty: 'impossible: no value has type Empty', Var: 'whatever the variable stands for',
  TyLam: 'nothing: a type operator is not a type of values', TyApp: 'whatever the type computes to', Alias: 'whatever its definition says', Kind: 'nothing: a kind is not a type',
  Top: 'any value at all', Ref: 'a location l',
  Mu: 'fold v as the type, for a value v of its unfolding',
  Dyn: 'a value of some ground type G, tagged with it: ⟨? ⇐ G⟩ v',
};

const LIMITS = { maxSteps: 20000, maxSize: 20000, maxWork: 1_500_000 };
const TRACE_SHOWN = 400;

/** A term, with the subterm at `mark` wrapped in a span of class `cls`. */
export function termView(t: Term, mark?: Path | null, cls = 'redex'): HTMLElement {
  if (!mark) return h('div', { class: 'term' }, print(t));
  const m = printMarked(t, mark);
  if (m.start < 0) return h('div', { class: 'term' }, m.text);
  return h('div', { class: 'term' }, m.text.slice(0, m.start), h('span', { class: cls }, m.text.slice(m.start, m.end)), m.text.slice(m.end));
}

const OUTCOME_TEXT: Record<Run['outcome'], string> = {
  value: 'a value',
  normal: 'a normal form',
  stuck: 'stuck',
  diverged: 'no answer: the evaluator gave up',
  'too-big': 'the term grew too large',
  blame: 'blame: a cast failed',
};

const clip = (s: string) => s.length > 90 ? s.slice(0, 87) + '…' : s;
const eqText = (e: Constraint) => `${printType(e.left)} = ${printType(e.right)}`;

class Lab extends HTMLElement {
  private level: Level = 'stlc';
  private tabs: Tab[] = [];
  private tab: Tab = 'run';
  private strategy: Strategy = 'cbv';
  private examples: Example[] = [];
  private editor!: ReturnType<typeof createEditor>;
  private program: Program | null = null;
  private checked: ItemResult[] = [];
  /** Fω: the program's type definitions, with their kinds. */
  private typeDefs: TypeDef[] = [];
  /** The type definition whose kinding derivation the Kinds tab shows. */
  private kindItem = -1;
  /** What the Type steps tab normalizes: 'def:Name' or 'conv:i'. */
  private tyPick = '';
  private runs = new Map<Strategy, Run>();
  private pos = 0;
  private treeItem = -1;
  /** Logic level: show the derivation with its terms (a typing derivation) instead of as a proof. */
  private showTerms = false;
  /** System F: show the derivation as a proof in second-order logic. */
  private asProof = false;
  private proofPos = 0;
  private proofSteps: { term: Term; rule?: string; path?: Path }[] | null = null;
  private unifyPos = 0;
  private unify: { c: Constraints; s: Solution } | null = null;
  /** The equation whose origin is highlighted in the Unify tab (an index into the constraints). */
  private unifyPick = -1;
  /** Chapter 13: which subsumption of the program the Subtyping tab shows, and the user's own question S <: T. */
  private subPick = -1;
  private subQuery = { S: '{x: Nat, y: Nat} -> {x: Nat}', T: '{x: Nat} -> Top', full: false };
  /** Chapter 14: iso- or equi-recursive types; the equivalence the Equivalence tab shows, and the user's own question S ≡ T. */
  private recMode: 'iso' | 'equi' = 'iso';
  private eqPick = -1;
  private eqQuery = { S: 'mu H. Nat -> H', T: 'mu H. Nat -> Nat -> H' };
  /** Chapter 15: the casts elaboration inserted, and the elaborated program (null if the program doesn't check). */
  private casts: CastInfo[] = [];
  private elab: Program | null = null;
  private timer: number | undefined;
  private tabBar!: HTMLElement;
  private controls!: HTMLElement;
  private panel!: HTMLElement;
  private select!: HTMLSelectElement;

  connectedCallback() {
    if (this.editor) return;
    this.level = (this.dataset.level as Level) ?? 'stlc';
    this.tabs = (this.dataset.tabs?.split(',') as Tab[] | undefined) ?? DEFAULT_TABS[this.level];
    this.tab = (this.dataset.tab as Tab) ?? this.tabs[0];
    this.strategy = (this.dataset.strategy as Strategy) ?? (this.level === 'untyped' ? 'normal' : 'cbv');
    if (this.dataset.query) {
      const [S, T = 'Top'] = this.dataset.query.split('|').map((x) => x.trim());
      this.subQuery = { S, T, full: false };
      this.eqQuery = { S, T };
    }
    if (this.dataset.mode === 'equi') this.recMode = 'equi';
    // An explicit list wins; a single `example` shows just that one (no picker);
    // only a Lab with neither falls back to every example of its level.
    const ids = this.dataset.examples?.split(',') ?? (this.dataset.example ? [this.dataset.example] : undefined);
    this.examples = ids ? ids.map((id) => exampleById(id)!).filter(Boolean) : EXAMPLES.filter((e) => e.level === this.level);
    const first = exampleById(this.dataset.example ?? '') ?? this.examples[0];

    this.select = h('select', { 'aria-label': 'Example' });
    for (const e of this.examples) this.select.append(h('option', { value: e.id }, e.title));
    if (this.examples.length < 2) this.select.hidden = true;
    this.select.value = first.id;
    this.select.addEventListener('change', () => {
      this.editor.setDoc(exampleById(this.select.value)!.source);
      this.analyze();
    });

    this.tabBar = h('div', { class: 'tabs', role: 'tablist' });
    for (const t of this.tabs) {
      const b = h('button', { role: 'tab', 'aria-selected': String(t === this.tab) }, t === 'erase' && this.level === 'rec' ? 'Erase fold' : TAB_NAMES[t]);
      b.addEventListener('click', () => { this.tab = t; this.render(); });
      this.tabBar.append(b);
    }
    if (this.tabs.length < 2) this.tabBar.hidden = true;

    const editorBox = h('div', { class: 'editor' });
    this.controls = h('div', { class: 'controls' });
    this.panel = h('div', { class: 'panel' });
    const toolbar = h('div', { class: 'toolbar' }, this.select);
    if (this.level === 'rec') {
      // chapter 14: the same program, checked with iso- or equi-recursive types
      const mode = h('select', { 'aria-label': 'Recursive types' },
        h('option', { value: 'iso' }, 'iso-recursive'), h('option', { value: 'equi' }, 'equi-recursive')) as HTMLSelectElement;
      mode.value = this.recMode;
      mode.addEventListener('change', () => { this.recMode = mode.value as 'iso' | 'equi'; this.analyze(); });
      toolbar.append(mode);
    }
    toolbar.append(this.tabBar);
    this.replaceChildren(toolbar, editorBox, this.controls, this.panel);
    this.editor = createEditor(editorBox, first.source, () => {
      clearTimeout(this.timer);
      this.timer = window.setTimeout(() => this.analyze(), 350);
    }, { level: this.level });
    this.analyze();
  }

  /**
   * The program the Run tab runs: the program itself, except for a gradually typed program
   * (chapter 15), whose elaboration has the casts that check the ? types at run time.
   */
  private get runnable(): Program | null {
    return this.level === 'bidi' && this.elab && this.casts.length ? this.elab : this.program;
  }

  private get defs(): Defs {
    return new Map(this.runnable?.defs.map((d) => [d.name, d.term]) ?? []);
  }

  private runWith(s: Strategy): Run | null {
    const prog = this.runnable;
    if (!prog?.main) return null;
    let r = this.runs.get(s);
    if (!r) {
      r = run(prog.main.term, s, this.defs, LIMITS);
      this.runs.set(s, r);
    }
    return r;
  }

  private analyze() {
    const src = this.editor.getDoc();
    const res = tryParse(src, this.level);
    this.runs.clear();
    this.pos = 0;
    this.proofSteps = null;
    this.unify = null;
    this.unifyPick = -1;
    if (!res.ok) {
      this.program = null;
      this.checked = [];
      this.typeDefs = [];
      const ann = new Map<number, Annotation>([[res.error.line, { text: res.error.message, cls: 'bad' }]]);
      this.editor.decorate(ann, new Map([[res.error.line, 'cm-line-error']]));
    } else {
      this.program = res.program;
      const typed = this.level === 'fomega' || this.level === 'sub' || this.level === 'rec' || (this.level !== 'untyped' && ['types', 'tree', 'theorem', 'inhabit', 'observe'].some((t) => this.tabs.includes(t as Tab)));
      this.typeDefs = this.level === 'fomega' ? checkTypeDefs(res.program) : [];
      this.checked = !typed ? [] : this.level === 'ml' ? inferProgram(res.program)
        : this.level === 'sub' ? checkProgramSub(res.program)
        : this.level === 'rec' ? checkProgram(res.program, undefined, { closedTypes: true, recursive: this.recMode, aliases: res.program.types })
        : this.level === 'bidi' ? this.checkBidi(res.program)
        : this.level === 'fomega' ? checkProgram(res.program, undefined, { closedTypes: true, typeDefs: defsMap(this.typeDefs) })
        : checkProgram(res.program, undefined, { closedTypes: this.level === 'systemf' });
      const ann = new Map<number, Annotation>();
      const lines = new Map<number, string>();
      for (const d of this.typeDefs) {
        if (d.kind) ann.set(d.line, { text: `${d.name} :: ${printKind(d.kind)}`, cls: 'good' });
        else {
          ann.set(d.line, { text: firstKindError(d.derivation)?.error ?? 'kind error', cls: 'bad' });
          lines.set(d.line, 'cm-line-error');
        }
      }
      if (this.kindItem >= this.typeDefs.length) this.kindItem = -1;
      for (const it of this.checked) {
        if (it.type) ann.set(it.line, { text: `${it.name ? it.name + ' ' : ''}: ${this.typeText(it)}`, cls: 'good' });
        else {
          const e = firstError(it.derivation);
          ann.set(it.line, { text: e?.error ?? 'type error', cls: 'bad' });
          lines.set(it.line, 'cm-line-error');
        }
      }
      this.editor.decorate(ann, lines);
      if (this.treeItem >= this.checked.length) this.treeItem = -1;
      this.subPick = -1;
      this.eqPick = -1;
    }
    this.render();
  }

  private typeText(it: ItemResult): string {
    if (this.level === 'ml') { const s = (it as MLItem).scheme; return s ? printScheme(s) : '?'; }
    return this.level === 'logic' ? printProp(it.type!) : printType(this.fold(it.type!));
  }

  /** Fold the program's type abbreviations back into types, for display. */
  private fold = (T: Type): Type => this.level === 'fomega' ? foldDefs(T, this.typeDefs) : foldAliases(T, this.program?.types ?? []);

  private render() {
    for (const [i, b] of [...this.tabBar.children].entries()) b.setAttribute('aria-selected', String(this.tabs[i] === this.tab));
    this.controls.replaceChildren();
    this.panel.replaceChildren();
    if (!this.program) {
      this.panel.append(h('p', { class: 'status bad' }, 'Syntax error'), h('p', { class: 'hint' }, 'Fix the highlighted line to continue.'));
      return;
    }
    switch (this.tab) {
      case 'run': return this.renderRun();
      case 'strategies': return this.renderStrategies();
      case 'types': return this.renderTypes();
      case 'tree': return this.renderTree();
      case 'debruijn': return this.renderDeBruijn();
      case 'safety': return this.renderSafety();
      case 'proof': return this.renderProof();
      case 'cps': return this.renderCps();
      case 'unify': return this.renderUnify();
      case 'erase': return this.renderErase();
      case 'theorem': return this.renderTheorem();
      case 'inhabit': return this.renderInhabitants();
      case 'encode': return this.renderEncode();
      case 'observe': return this.renderObserve();
      case 'kinds': return this.renderKinds();
      case 'tysteps': return this.renderTypeSteps();
      case 'subtype': return this.renderSubtype();
      case 'equiv': return this.renderEquiv();
      case 'annots': return this.renderAnnotations();
      case 'elab': return this.renderElaborate();
    }
  }

  // ---------- Run ----------

  private renderRun() {
    if (this.level === 'untyped' || this.level === 'stlc') {
      const sel = h('select', { 'aria-label': 'Evaluation strategy' });
      for (const s of STRATEGIES) sel.append(h('option', { value: s.id }, s.name));
      sel.value = this.strategy;
      sel.addEventListener('change', () => { this.strategy = sel.value as Strategy; this.pos = 0; this.render(); });
      this.controls.append(h('label', {}, 'Strategy ', sel));
    }
    const r = this.runWith(this.strategy);
    if (!r) {
      this.panel.append(h('p', { class: 'hint' }, 'Nothing to run: end the program with an expression (a line that is not a definition).'));
      return;
    }
    const n = r.steps.length;
    this.pos = Math.min(this.pos, n);

    const btn = (label: string, title: string, to: () => number) => {
      const b = h('button', { title, 'aria-label': title }, label);
      b.addEventListener('click', () => { this.pos = Math.max(0, Math.min(n, to())); this.render(); });
      return b;
    };
    const range = h('input', { type: 'range', min: '0', max: String(n), value: String(this.pos), 'aria-label': 'Step' });
    range.addEventListener('input', () => { this.pos = Number(range.value); this.render(); });
    this.controls.append(h('div', { class: 'stepper' },
      btn('⏮', 'Start', () => 0), btn('◀', 'Previous step', () => this.pos - 1), btn('▶', 'Next step', () => this.pos + 1), btn('⏭', 'End', () => n),
      range, h('span', { class: 'counter' }, `step ${this.pos} / ${n}`)));

    if (this.checked.some((it) => !it.type)) {
      this.panel.append(h('p', { class: 'hint warn-note' }, '⚠ The type checker rejects this program. Evaluation ignores types, so you can run it anyway.'));
    }

    if (this.runnable !== this.program) {
      this.panel.append(h('p', { class: 'hint' }, `This runs the elaborated program (see the Elaborate tab): its ${this.casts.length} cast${this.casts.length === 1 ? '' : 's'} check the ? types as the program runs.`));
    }
    const cur = this.pos === 0 ? this.runnable!.main!.term : r.steps[this.pos - 1].after;
    const next = r.steps[this.pos];
    const store = this.pos === 0 ? undefined : r.steps[this.pos - 1].store;
    const storeLine = () => this.level === 'sub' && h('p', { class: 'store' }, h('span', { class: 'muted' }, 'store μ: '), store?.length ? h('code', {}, printStore(store)) : h('span', { class: 'muted' }, 'empty'));
    if (next) {
      this.panel.append(termView(cur, next.path));
      const sl = storeLine();
      if (sl) this.panel.append(sl);
      const chain = h('p', { class: 'next-step' }, h('span', { class: 'muted' }, 'next step: '), h('span', { class: 'rulechain' }, next.rules.join(' ← ')));
      if (next.unfolded) chain.append(h('span', { class: 'muted' }, `  (unfold the definition of ${next.unfolded})`));
      for (const rn of next.renamings) chain.append(h('span', { class: 'rename' }, `  rename ${rn.from} to ${rn.to} to avoid capture`));
      this.panel.append(chain);
      const why = h('details', { class: 'why' }, h('summary', {}, 'Why this step? (its derivation)'));
      why.addEventListener('toggle', () => {
        if (why.open && why.children.length === 1) why.append(h('div', { class: 'dt-scroll' }, renderTree(stepView(next))));
      }, { once: false });
      this.panel.append(why);
    } else {
      this.panel.append(termView(cur, r.outcome === 'stuck' ? r.stuckAt : null, 'stuck'));
      const sl = storeLine();
      if (sl) this.panel.append(sl);
      this.panel.append(this.outcomeLine(r));
    }

    // The whole trace, clickable.
    const list = h('ol', { class: 'trace', start: '0' });
    const shown = Math.min(n, TRACE_SHOWN);
    for (let k = 0; k <= shown; k++) {
      const t = k === 0 ? this.runnable!.main!.term : r.steps[k - 1].after;
      const text = print(t);
      const li = h('li', { class: k === this.pos ? 'current' : '' },
        h('span', { class: 'arrow' }, k === 0 ? ' ' : '⟶'), h('code', {}, text.length > 160 ? text.slice(0, 157) + '…' : text),
        k > 0 ? h('span', { class: 'rulechain' }, r.steps[k - 1].rules[r.steps[k - 1].rules.length - 1]) : '');
      li.addEventListener('click', () => { this.pos = k; this.render(); });
      list.append(li);
    }
    if (n > shown) list.append(h('li', { class: 'muted' }, `… ${n - shown} more steps (use the slider)`));
    this.panel.append(h('details', { class: 'trace-box', ...(n <= 40 ? { open: '' } : {}) }, h('summary', {}, `Trace (${n} step${n === 1 ? '' : 's'})`), list));
    // Keep the current step visible inside the trace, without scrolling the page
    // (scrollIntoView would also scroll the window, e.g. when the page loads).
    const curLi = list.querySelector<HTMLElement>('.current');
    if (curLi) {
      const top = curLi.offsetTop, bottom = top + curLi.offsetHeight;
      if (top < list.scrollTop) list.scrollTop = top;
      else if (bottom > list.scrollTop + list.clientHeight) list.scrollTop = bottom - list.clientHeight;
    }
  }

  private outcomeLine(r: Run): HTMLElement {
    const p = h('div', { class: 'outcome' });
    const good = r.outcome === 'value' || r.outcome === 'normal';
    p.append(h('p', { class: `status ${good ? 'good' : 'bad'}` }, `Result: ${OUTCOME_TEXT[r.outcome]}`));
    if (r.outcome === 'blame' && r.final.tag === 'Blame') {
      const label = r.final.label, c = this.casts.find((c) => c.label === label);
      p.append(h('p', { class: 'hint' }, `The cast ${label}`, c ? ` ⟨${printType(this.fold(c.to))} ⇐ ${printType(this.fold(c.from))}⟩, on ${clip(print(c.term))},` : '',
        ' received a value of another type, so the program stopped: a well-typed gradual program can fail, but only at a cast, never by getting stuck. The cast says where the ? hid the error.'));
    } else if (r.outcome === 'stuck') {
      p.append(h('p', { class: 'hint' }, 'No rule applies, but this is not a value: the program went wrong. The highlighted part is where it is stuck.'));
    } else if (r.outcome === 'diverged') {
      p.append(h('p', { class: 'hint' }, 'The evaluator gave up. This program may run forever.'));
    } else if (r.outcome === 'value' && isFull(this.strategy) === false && this.level === 'untyped') {
      const nf = run(r.final, 'normal', this.defs, LIMITS);
      const reading = nf.outcome === 'normal' ? readBack(nf.final, this.defs) : [];
      p.append(h('p', { class: 'hint' }, 'Weak strategies stop at the first λ: they don\'t evaluate function bodies.'));
      if (reading.length) p.append(h('p', {}, `Its normal form is ${reading.join(', ')}.`));
    }
    if (r.outcome === 'normal' && this.level === 'untyped') {
      const reading = readBack(r.final, this.defs);
      if (reading.length) p.append(h('p', {}, `This is ${reading.join(', ')}.`));
    }
    return p;
  }

  // ---------- Strategies ----------

  private renderStrategies() {
    if (!this.program?.main) {
      this.panel.append(h('p', { class: 'hint' }, 'Nothing to run: end the program with an expression.'));
      return;
    }
    const table = h('table', { class: 'strategies' },
      h('thead', {}, h('tr', {}, h('th', {}, 'Strategy'), h('th', {}, 'Steps'), h('th', {}, 'Outcome'), h('th', {}, 'Result'))));
    const body = h('tbody');
    for (const s of STRATEGIES) {
      const r = this.runWith(s.id)!;
      const good = r.outcome === 'value' || r.outcome === 'normal';
      let result = r.outcome === 'diverged' || r.outcome === 'too-big' ? '—' : print(r.final);
      if (result.length > 70) result = result.slice(0, 67) + '…';
      let reading: string[] = [];
      if (this.level === 'untyped' && r.outcome === 'normal') reading = readBack(r.final, this.defs);
      if (this.level === 'untyped' && r.outcome === 'value') {
        const nf = run(r.final, 'normal', this.defs, LIMITS);
        if (nf.outcome === 'normal') reading = readBack(nf.final, this.defs).map((x) => `normal form: ${x}`);
      }
      const tr = h('tr', {}, h('td', {}, s.name), h('td', { class: 'num' }, r.steps.length.toLocaleString('en')),
        h('td', { class: good ? 'good' : 'bad' }, OUTCOME_TEXT[r.outcome]),
        h('td', {}, h('code', {}, result), reading.length ? h('div', { class: 'muted small' }, reading.join(', ')) : ''));
      tr.addEventListener('click', () => { this.strategy = s.id; this.tab = 'run'; this.pos = 0; this.render(); });
      body.append(tr);
    }
    table.append(body);
    this.panel.append(table, h('p', { class: 'hint' }, 'Click a row to step through that run.'));
  }

  // ---------- Types ----------

  private renderTypes() {
    const ok = this.checked.every((it) => it.type);
    this.panel.append(h('p', { class: `status ${ok ? 'good' : 'bad'}` }, ok ? 'Well typed' : 'Ill typed'));
    const list = h('ul', { class: 'types-list' });
    for (const [i, it] of this.checked.entries()) {
      const name = it.name ?? (this.level === 'arith' ? 'the program' : 'the result');
      const li = h('li', {}, h('span', { class: 'ln' }, `line ${it.line}`), ' ', h('strong', {}, name), ' ');
      if (it.type) {
        li.append(h('span', { class: 'j-colon' }, ': '), h('code', { class: 'j-type' }, this.typeText(it)));
        if (this.level === 'logic') li.append(h('span', { class: 'muted' }, ', a proof of '), h('code', { class: 'j-type' }, printProp(it.type)));
      }
      else li.append(h('span', { class: 'bad' }, firstError(it.derivation)?.error ?? 'type error'));
      if (this.tabs.includes('tree')) {
        const b = h('button', { class: 'linkish' }, 'derivation');
        b.addEventListener('click', () => { this.treeItem = i; this.tab = 'tree'; this.render(); });
        li.append(' ', b);
      }
      list.append(li);
    }
    this.panel.append(list);
  }

  // ---------- Derivation ----------

  private renderTree() {
    if (!this.checked.length) return;
    const idx = this.treeItem >= 0 ? this.treeItem : this.checked.length - 1;
    if (this.checked.length > 1) {
      const sel = h('select', { 'aria-label': 'Which definition' });
      for (const [i, it] of this.checked.entries()) sel.append(h('option', { value: String(i) }, it.name ?? 'the result'));
      sel.value = String(idx);
      sel.addEventListener('change', () => { this.treeItem = Number(sel.value); this.render(); });
      this.controls.append(h('label', {}, 'Derivation of ', sel));
    }
    const it = this.checked[idx];
    const logic = (this.level === 'logic' && !this.showTerms) || (this.level === 'systemf' && this.asProof);
    if (this.level === 'logic') {
      const box = h('input', { type: 'checkbox', ...(this.showTerms ? { checked: '' } : {}) }) as HTMLInputElement;
      box.addEventListener('change', () => { this.showTerms = box.checked; this.render(); });
      this.controls.append(h('label', {}, box, ' show the terms (typing derivation)'));
    }
    if (this.level === 'systemf') {
      const box = h('input', { type: 'checkbox', ...(this.asProof ? { checked: '' } : {}) }) as HTMLInputElement;
      box.addEventListener('change', () => { this.asProof = box.checked; this.render(); });
      this.controls.append(h('label', {}, box, ' read it as a proof'));
    }
    // in Fω, show the types as the checker computed them: folding definitions back would hide the ≡ steps
    const view = derivationView(it.derivation, { showCtx: this.level !== 'arith', foldBelow: 7, logic, fold: this.level === 'fomega' ? undefined : this.fold });
    this.panel.append(h('div', { class: 'dt-scroll' }, renderTree(view)));
    if (this.level === 'fomega') {
      this.panel.append(h('p', { class: 'hint' }, 'Γ lists the type variables, with their kinds when they are not *, and the variables bound by λ. Fω adds premises Γ ⊢ T :: K that check the types in the program (click ⋯ to see their kinding derivations), and ≡ where the checker compared two types written differently, by normalizing both. Types are shown as the checker computed them. Click a judgment to fold it.'));
      return;
    }
    if (this.level === 'systemf') {
      this.panel.append(h('p', { class: 'hint' }, logic
        ? 'Second-order logic: ∀I proves ∀X. P by proving P for an arbitrary X (a type variable in the context); ∀E specializes it to any proposition. ∃I proves ∃X. P from P for one particular X, the witness; ∃E uses ∃X. P by assuming P for a new X.'
        : 'Γ lists the type variables bound by Λ or by opening a package, and the variables bound by λ. Click a judgment to fold it.'));
      return;
    }
    if (this.level === 'logic') {
      this.panel.append(h('p', { class: 'hint' }, logic
        ? 'A proof in natural deduction: each line is a proposition, proved from the ones above it by the named rule. Tick the box to see the same tree as a typing derivation.'
        : 'The same tree as a typing derivation: erase the terms and rename the rules, and you get the proof.'));
      return;
    }
    if (this.level === 'sub') {
      this.panel.append(h('p', { class: 'hint' }, 'T-Sub marks each place where a term is used at a supertype of its type: an argument passed to a function, the branches of an if (at their join), a variable promoted to its bound. Its subtyping premise S <: T is folded: click ⋯ to see its derivation. Γ lists the type variables with their bounds, and the variables bound by λ. Click a judgment to fold it.'));
      return;
    }
    if (this.level === 'bidi') {
      this.panel.append(h('p', { class: 'hint' }, 'Each judgment has a mode. Γ ⊢ t ⇒ T: the checker found T (synthesis, the type is an output). Γ ⊢ t ⇐ T: T was known before, and the checker checked t against it (the type is an input). Sub⇐ switches from checking to synthesis, then compares the two types; with ?, it asks only for consistency (~), and the elaborated program gets a cast. Click a judgment to fold it.'));
      return;
    }
    if (this.level === 'rec') {
      this.panel.append(h('p', { class: 'hint' }, this.recMode === 'iso'
        ? 'Iso-recursive types: T-Fold turns a term of the unfolding [X := μX. T] T into a μX. T, and T-Unfold goes back. No other rule looks inside a μ. Click a judgment to fold it.'
        : 'Equi-recursive types: a μ type is equal to its unfolding, so wherever the checker compared two types written differently, or looked inside a μ, there is a premise S ≡ T, folded under ⋯: its derivation is in the Equivalence tab. Click a judgment to fold it.'));
      return;
    }
    if (this.level === 'ml') {
      this.panel.append(h('p', { class: 'hint' }, 'Every unknown is replaced by its solution; the ones left are named α, β, …. Γ shows the variables bound by λ, case and let, with the type scheme of each let. Click a judgment to fold it.'));
      return;
    }
    this.panel.append(h('p', { class: 'hint' }, this.level === 'arith'
      ? 'Read it bottom-up: each judgment holds because of the ones above its bar. Click a judgment to fold it.'
      : 'Γ lists the variables bound by λ. Definitions are part of the context too, but are not shown. Click a judgment to fold it.'));
  }

  // ---------- Normalize: proof simplification = reduction ----------

  private renderProof() {
    if (!this.program?.main) {
      this.panel.append(h('p', { class: 'hint' }, 'Nothing to normalize: end the program with an expression (the proof to simplify).'));
      return;
    }
    if (this.checked.some((it) => !it.type)) {
      this.panel.append(h('p', { class: 'status bad' }, 'Not a proof'), h('p', { class: 'hint' }, 'The program is ill typed, so it proves nothing. Fix the type errors first.'));
      return;
    }
    if (!this.proofSteps) {
      let t = inlineDefs(this.program)!;
      const steps: { term: Term; rule?: string; path?: Path }[] = [{ term: t }];
      for (let k = 0; k < PROOF_STEPS; k++) {
        const r = redexes(t)[0];
        if (!r) break;
        steps[steps.length - 1].rule = r.rule;
        steps[steps.length - 1].path = r.path;
        t = replaceAt(t, r.path, r.reduct);
        steps.push({ term: t });
      }
      this.proofSteps = steps;
      this.proofPos = 0;
    }
    const steps = this.proofSteps, n = steps.length - 1;
    const btn = (label: string, title: string, to: () => number) => {
      const b = h('button', { title, 'aria-label': title }, label);
      b.addEventListener('click', () => { this.proofPos = Math.max(0, Math.min(n, to())); this.render(); });
      return b;
    };
    this.controls.append(h('div', { class: 'stepper' },
      btn('⏮', 'Start', () => 0), btn('◀', 'Previous step', () => this.proofPos - 1), btn('▶', 'Next step', () => this.proofPos + 1), btn('⏭', 'End', () => n),
      h('span', { class: 'counter' }, `step ${this.proofPos} / ${n}`)));
    const cur = steps[this.proofPos];
    const d = derive(cur.term);
    const rules = (x: typeof d): number => 1 + x.premises.reduce((k, p) => k + rules(p), 0);
    this.panel.append(termView(cur.term, cur.rule ? cur.path : null));
    if (cur.rule) {
      this.panel.append(h('p', { class: 'next-step' }, h('span', { class: 'muted' }, 'next: remove a detour: '), DETOURS[cur.rule] ?? cur.rule,
        h('span', { class: 'rulechain' }, `  (${cur.rule})`)));
    } else {
      this.panel.append(h('p', { class: 'status good' }, n ? `A normal proof: no detours left, after ${n} step${n === 1 ? '' : 's'}.` : 'Already a normal proof: it has no detours.'));
    }
    this.panel.append(h('p', { class: 'muted small' }, `The proof below uses ${rules(d)} rules. It proves `, h('code', {}, printProp(d.type!)), ' at every step.'));
    this.panel.append(h('div', { class: 'dt-scroll' }, renderTree(derivationView(d, { logic: true, showCtx: false, foldBelow: 9 }))));
  }

  // ---------- CPS: the continuation-passing style transform ----------

  private renderCps() {
    if (!this.program?.main) {
      this.panel.append(h('p', { class: 'hint' }, 'Nothing to translate: end the program with an expression.'));
      return;
    }
    if (this.checked.some((it) => !it.type)) {
      this.panel.append(h('p', { class: 'status bad' }, 'Ill typed'), h('p', { class: 'hint' }, 'The CPS transform is defined on well-typed programs. Fix the type errors first.'));
      return;
    }
    const t = inlineDefs(this.program)!;
    let c: ReturnType<typeof cps>;
    try { c = cps(t); } catch (e) {
      if (!(e instanceof CpsError)) throw e;
      this.panel.append(h('p', { class: 'hint' }, `Not available for this program: ${e.message}.`));
      return;
    }
    const R = c.answer;
    const full = { tag: 'Arrow', from: { tag: 'Arrow', from: c.target, to: { tag: 'Var', name: R } }, to: { tag: 'Var', name: R } } as Type;
    const d = derive(c.term);
    this.panel.append(
      h('p', {}, 'The program has type ', h('code', {}, printType(c.source)), '. Its CPS version takes a continuation ', h('code', {}, `k : ${printType({ tag: 'Arrow', from: c.target, to: { tag: 'Var', name: R } })}`),
        ` (what to do with the value; ${R} is the type of the final answer) and has type`),
      h('div', { class: 'term' }, printType(full)),
      h('p', {}, `Read ${R} as ⊥, and this type is the proposition `, h('code', {}, printProp(substType(full, R, Empty))),
        ': the double negation of the original type, with every function type A → B translated to A → ¬¬B.'),
      h('p', { class: 'termhead' }, 'The translated program'),
      termView(c.term),
      h('p', { class: d.type && typeEq(d.type, full) ? 'good small' : 'bad small' }, d.type && typeEq(d.type, full)
        ? `✓ The type checker confirms it: this term has type ${printType(full)}.`
        : `✗ The translated term doesn't have the expected type (a bug in the translation).`));
    if (JSON.stringify(t).includes('"tag":"CallCC"')) {
      this.panel.append(h('p', {}, h('strong', {}, 'No callcc is left. '), 'Each continuation became an ordinary function: callcc just passes the current one, k, to its argument, as a function that ignores the continuation it is given.'));
    }
    if (runnable(c)) {
      const r1 = this.runWith('cbv');
      const r2 = run(withIdentity(c), 'cbv', new Map(), LIMITS);
      if (r1 && r2.outcome === 'value') {
        this.panel.append(h('p', {}, 'Run it with the identity continuation ', h('code', {}, `λx:${printType(c.target)}. x`), ` (so ${R} = ${printType(c.target)}): it computes `,
          h('code', {}, print(r2.final)), ` in ${r2.steps.length} steps. The original program computes `, h('code', {}, print(r1.final)), ` in ${r1.steps.length} steps.`));
      }
    }
  }

  // ---------- Erase: run the program without its types ----------

  private renderErase() {
    if (!this.program?.main) {
      this.panel.append(h('p', { class: 'hint' }, 'Nothing to run: end the program with an expression.'));
      return;
    }
    if (this.level === 'rec') return this.renderEraseFolds();
    const defs = new Map([...this.defs].map(([x, t]) => [x, erase(t)]));
    const e = erase(this.program.main.term);
    const r1 = this.runWith('cbv')!, r2 = run(e, 'cbv', defs, LIMITS);
    const same = print(erase(r1.final)) === print(r2.final);
    const typeSteps = r1.steps.filter((s) => s.rules[s.rules.length - 1] === 'E-TAppTAbs').length;
    this.panel.append(
      h('p', {}, 'Without its Λs, type applications and annotations, the program is an untyped λ-term:'),
      termView(e),
      h('table', { class: 'strategies' },
        h('thead', {}, h('tr', {}, h('th', {}, ''), h('th', {}, 'Steps'), h('th', {}, 'Result'))),
        h('tbody', {},
          h('tr', {}, h('td', {}, 'with types'), h('td', { class: 'num' }, String(r1.steps.length)), h('td', {}, h('code', {}, clip(print(r1.final))))),
          h('tr', {}, h('td', {}, 'erased'), h('td', { class: 'num' }, String(r2.steps.length)), h('td', {}, h('code', {}, clip(print(r2.final))))))),
      h('p', { class: same ? 'good' : 'bad' }, !same ? '✗ The two results differ after erasure.'
        : r1.steps.length - typeSteps === r2.steps.length
          ? `✓ The erased program computes the erasure of the same result, in ${typeSteps} fewer step${typeSteps === 1 ? '' : 's'}: the E-TAppTAbs steps, which only pass types around, disappear.`
          : `✓ The erased program computes the erasure of the same result, in ${r2.steps.length} steps instead of ${r1.steps.length}.`));
  }

  // ---------- Encode ∃: existential types are definable with ∀ ----------

  private renderEncode() {
    let enc: ReturnType<typeof encodeProgram>;
    try {
      enc = encodeProgram(this.program!);
    } catch (e) {
      if (!(e instanceof EncodeError)) throw e;
      this.panel.append(h('p', { class: 'hint' }, 'Fix the type errors first: the encoding needs the types of the program.'));
      return;
    }
    this.panel.append(h('p', {}, 'Every ∃X. T becomes ∀R. (∀X. T → R) → R. A package becomes a function that gives its witness type and its implementation to a client k, and opening a package applies it to the client:'));
    this.panel.append(fitColumns(h('pre', { class: 'term encoded' }), (w) => {
      const lines: string[] = [];
      for (const a of enc.types) lines.push(`type ${a.name} = ${printType(a.type)}`);
      for (const it of enc.items) lines.push(layout(itemDoc(it.name ? `let ${it.name} = ` : '', it.term), w));
      return lines.join(lines.some((l) => l.includes('\n')) ? '\n\n' : '\n');
    }));
    const rows = h('tbody');
    for (const it of enc.items) {
      const ok = !!it.checkedType && typeEq(it.checkedType, it.encodedType);
      rows.append(h('tr', {},
        h('td', {}, h('strong', {}, it.name ?? 'the result')),
        h('td', {}, h('code', {}, printType(this.fold(it.type)))),
        h('td', {}, h('code', {}, printType(it.encodedType))),
        h('td', { class: ok ? 'good' : 'bad' }, ok ? '✓' : '✗')));
    }
    this.panel.append(h('div', { class: 'table-scroll' }, h('table', { class: 'strategies' },
      h('thead', {}, h('tr', {}, h('th', {}, ''), h('th', {}, 'Type'), h('th', {}, 'Encoded'), h('th', {}, 'Checks'))), rows)));
    const bad = enc.items.filter((it) => !it.checkedType || !typeEq(it.checkedType, it.encodedType));
    this.panel.append(h('p', { class: bad.length ? 'bad small' : 'good small' }, bad.length
      ? '✗ The type checker rejects part of the encoded program (a bug in the encoding).'
      : '✓ The encoded program uses no ∃, and the System F type checker gives each item the encoding of its type.'));
    const main = enc.items.find((it) => !it.name);
    if (main && !hasExists(main.type) && this.program!.main) {
      const r1 = this.runWith('cbv')!;
      const r2 = run(enc.program.main!.term, 'cbv', new Map(enc.program.defs.map((d) => [d.name, d.term])), LIMITS);
      if (r1.outcome === 'value' && r2.outcome === 'value') {
        const same = print(erase(r1.final)) === print(erase(r2.final));
        this.panel.append(h('p', {}, 'Run both: the original program computes ', h('code', {}, clip(print(r1.final))), ` in ${r1.steps.length} steps, the encoded one `,
          h('code', {}, clip(print(r2.final))), ` in ${r2.steps.length} steps.`, same ? '' : ' The results differ!'));
      }
    }
  }

  // ---------- Kinds: the kind of each type definition (chapter 12) ----------

  private renderKinds() {
    const defs = this.typeDefs;
    if (!defs.length) {
      this.panel.append(h('p', { class: 'hint' }, 'Define types to see their kinds: type Pair A B = …'));
      return;
    }
    const ok = defs.every((d) => d.kind);
    this.panel.append(h('p', { class: `status ${ok ? 'good' : 'bad'}` }, ok ? 'Well kinded' : 'Ill kinded'));
    const pick = this.kindItem >= 0 ? this.kindItem : Math.max(0, defs.findIndex((d) => !d.kind) >= 0 ? defs.findIndex((d) => !d.kind) : defs.length - 1);
    const list = h('ul', { class: 'types-list' });
    for (const [i, d] of defs.entries()) {
      const li = h('li', { class: i === pick ? 'picked' : '' }, h('span', { class: 'ln' }, `line ${d.line}`), ' ', h('strong', {}, d.name), ' ');
      if (d.kind) li.append(h('span', { class: 'j-colon' }, ':: '), h('code', { class: 'j-kind' }, printKind(d.kind)));
      else li.append(h('span', { class: 'bad' }, firstKindError(d.derivation)?.error ?? 'kind error'));
      const b = h('button', { class: 'linkish' }, 'derivation');
      b.addEventListener('click', () => { this.kindItem = i; this.render(); });
      li.append(' ', b);
      if (d.kind && this.tabs.includes('tysteps')) {
        const s = h('button', { class: 'linkish' }, 'normalize');
        s.addEventListener('click', () => { this.tyPick = `def:${d.name}`; this.tab = 'tysteps'; this.render(); });
        li.append(' ', s);
      }
      list.append(li);
    }
    this.panel.append(list);
    const d = defs[pick];
    this.panel.append(h('p', { class: 'termhead' }, `The kinding derivation of ${d.name}`),
      h('div', { class: 'dt-scroll' }, renderTree(kindingView(d.derivation))),
      h('p', { class: 'hint' }, 'The kinding rules are the typing rules of the simply typed λ-calculus, one level up: K-TVar, K-Abs and K-App are T-Var, T-Abs and T-App, with kinds for types. →, ×, ∀ and the others are constants that take types of kind *. Click a judgment to fold it.'));
  }

  // ---------- Type steps: normalizing types (chapter 12) ----------

  private renderTypeSteps() {
    const defs = defsMap(this.typeDefs);
    // what to normalize: the definitions, and the equivalences the type checker used
    const choices: { key: string; label: string; types: Type[] }[] = [];
    for (const d of this.typeDefs) if (d.kind) choices.push({ key: `def:${d.name}`, label: `type ${d.name}`, types: [d.type] });
    const seen = new Set<string>();
    const walk = (d: ItemResult['derivation']) => {
      for (const [S, T] of d.conv ?? []) {
        const label = `${printType(S)} ≡ ${printType(T)}`;
        if (seen.has(label)) continue;
        seen.add(label);
        choices.push({ key: `conv:${label}`, label: clip(label), types: [S, T] });
      }
      d.premises.forEach(walk);
    };
    for (const it of this.checked) walk(it.derivation);
    if (!choices.length) {
      this.panel.append(h('p', { class: 'hint' }, 'Nothing to normalize: define well-kinded types (type T = …), or use types that the checker must compare.'));
      return;
    }
    const cur = choices.find((c) => c.key === this.tyPick) ?? choices.find((c) => c.key.startsWith('conv:')) ?? choices[0];
    const sel = h('select', { 'aria-label': 'Which type' });
    for (const c of choices) sel.append(h('option', { value: c.key }, c.label));
    sel.value = cur.key;
    sel.addEventListener('change', () => { this.tyPick = sel.value; this.render(); });
    this.controls.append(h('label', {}, 'Normalize ', sel));

    const normals: Type[] = [];
    for (const T of cur.types) {
      const r = typeSteps(T, defs);
      normals.push(r.normal);
      const list = h('ol', { class: 'trace tysteps', start: '0' });
      const row = (k: number, s: TypeStep | null, T: Type) => {
        const m = s ? printTypeMarked(T, s.path) : null;
        const code = !m || m.start < 0 ? h('code', {}, printType(T))
          : h('code', {}, m.text.slice(0, m.start), h('span', { class: 'redex' }, m.text.slice(m.start, m.end)), m.text.slice(m.end));
        return h('li', {}, h('span', { class: 'arrow' }, k === 0 ? ' ' : '⟶'), code,
          s ? h('span', { class: 'rulechain' }, s.rule === 'δ' ? `  next: δ, unfold ${s.unfolded}` : '  next: β') : h('span', { class: 'rulechain' }, '  normal form'));
      };
      r.steps.forEach((s, k) => list.append(row(k, s, s.type)));
      list.append(row(r.steps.length, null, r.normal));
      this.panel.append(list);
      if (!r.complete) this.panel.append(h('p', { class: 'bad small' }, 'Stopped after 200 steps.'));
    }
    if (cur.types.length === 2) {
      const same = typeEq(normals[0], normals[1]);
      this.panel.append(h('p', { class: same ? 'good' : 'bad' }, same
        ? '✓ Both types have the same normal form (up to the names of bound variables), so they are equivalent: a term of one type also has the other.'
        : '✗ The normal forms differ.'));
    }
    this.panel.append(h('p', { class: 'hint' }, 'δ replaces a defined name by its definition; β applies a type operator λX. T to an argument U, giving [X := U] T. The highlighted part is the next redex, the leftmost-outermost one. Kinds guarantee that this stops.'));
  }

  // ---------- Observe: can a client tell two implementations apart? ----------

  private renderObserve() {
    const groups = packageGroups(this.checked);
    if (!groups.length) {
      this.panel.append(h('p', { class: 'hint' }, this.checked.some((it) => !it.type)
        ? 'Fix the type errors first.'
        : 'Define packages, {*T, t} as ∃X. {…}, to compare them.'));
      return;
    }
    for (const g of groups) {
      const box = h('div', { class: 'theorem' },
        h('p', { class: 'termhead' }, ...g.names.flatMap((n, i) => i ? [', ', h('strong', {}, n)] : [h('strong', {}, n)]), ' : ', h('code', {}, printType(this.fold(g.type)))));
      if (g.names.length < 2) {
        box.append(h('p', { class: 'muted small' }, 'Only one package has this type: define another one to compare them.'));
        this.panel.append(box);
        continue;
      }
      const o = observe(g.names, g.type, this.defs);
      if (o.status === 'untestable') {
        box.append(h('p', { class: 'muted small' }, `Not tested: ${o.reason}.`));
      } else if (o.status === 'agree') {
        box.append(h('p', { class: 'good small' }, `✓ ${o.clients} different clients observe the same results with each package, for example:`),
          h('ul', { class: 'eqs' }, ...o.examples.map((c) => h('li', {}, h('code', {}, print(c))))));
      } else {
        const rows = h('tbody', {}, ...o.results.map((r) => h('tr', {}, h('td', {}, h('strong', {}, r.name)), h('td', {}, h('code', {}, r.value)))));
        box.append(h('div', { class: 'outcome' },
          h('p', { class: 'status bad' }, '✗ A client tells them apart'),
          h('div', { class: 'term' }, `let {X, m} = … in ${print(o.client)}`),
          h('table', { class: 'strategies' }, h('thead', {}, h('tr', {}, h('th', {}, 'package'), h('th', {}, 'result'))), rows)));
      }
      this.panel.append(box);
    }
    this.panel.append(h('p', { class: 'hint' }, 'A client opens the package as m, builds values of the abstract type X with its operations, and observes one with an operation that returns Nat, Bool or Unit. The clients are generated at random; when some of them tell the packages apart, the smallest one is shown.'));
  }

  // ---------- Free theorem: what the type of a definition says about it ----------

  private renderTheorem() {
    const items = this.checked.filter((it) => it.name && it.type?.tag === 'Forall');
    if (!items.length) {
      this.panel.append(h('p', { class: 'hint' }, this.checked.some((it) => !it.type)
        ? 'Fix the type errors first.'
        : 'Define something with a polymorphic type (a ∀ in front) to see its free theorem.'));
      return;
    }
    const names = this.program!.defs.map((d) => d.name);
    for (const it of items) {
      const f = freeTheorem(it.name!, it.type!, names)!;
      const box = h('div', { class: 'theorem' },
        h('p', { class: 'termhead' }, h('strong', {}, it.name!), ' : ', h('code', {}, printType(this.fold(it.type!)))),
        h('pre', { class: 'term formula' }, printFormula(f)));
      const r = testTheorem(f, this.defs);
      if (r.status === 'ok') {
        box.append(h('p', { class: 'good small' }, `✓ Tested with every type at Nat, the functions h among a few from Nat to Nat, and random arguments: it held in all ${r.trials} cases.`));
      } else if (r.status === 'fail') {
        const uses = JSON.stringify(this.program!.defs.find((d) => d.name === it.name)?.term ?? '').includes('PolyEq');
        box.append(h('div', { class: 'outcome' },
          h('p', { class: 'status bad' }, '✗ The theorem fails'),
          h('p', {}, 'With every type at Nat and ', ...r.assignment.flatMap(({ name, value }, i) => [i ? ', ' : '', h('code', {}, `${name} = ${value}`)]), ':'),
          h('div', { class: 'term' }, r.equation),
          h('p', {}, 'The left side computes ', h('code', {}, r.left), ' and the right side ', h('code', {}, r.right), '. ',
            uses ? `${it.name} is not parametric: it uses eq, which looks at the values of type X.` : `${it.name} is not parametric.`)));
      } else {
        box.append(h('p', { class: 'muted small' }, r.status === 'untestable' ? `Not tested automatically: ${r.reason}.` : r.message));
      }
      this.panel.append(box);
    }
    this.panel.append(h('p', { class: 'hint' }, 'The types A, B, … and the functions h, k, … are arbitrary. Type arguments are left out: f x stands for f [A] x on the left of an equation, and f [B] x on the right.'));
  }

  // ---------- Inhabitants: every term of a type ----------

  private renderInhabitants() {
    const groups: { title: string; type: Type; defs: { name: string; term: Term }[] }[] = [];
    for (const a of this.program!.types ?? []) groups.push({ title: a.name, type: a.type, defs: [] });
    for (const it of this.checked) {
      if (!it.name || it.type?.tag !== 'Forall') continue;
      const term = this.program!.defs.find((d) => d.name === it.name)!.term;
      const g = groups.find((g) => typeEq(g.type, it.type!));
      if (g) g.defs.push({ name: it.name, term });
      else groups.push({ title: it.name, type: it.type, defs: [{ name: it.name, term }] });
    }
    if (!groups.length) {
      this.panel.append(h('p', { class: 'hint' }, 'Write a polymorphic type, as type T = forall X. …, or a definition with a polymorphic type, to see the terms of its type.'));
      return;
    }
    for (const g of groups) {
      const inh = inhabitants(g.type);
      const isAlias = !g.defs.some((d) => d.name === g.title);
      const box = h('div', { class: 'theorem' },
        h('p', { class: 'termhead' }, h('strong', {}, g.title), isAlias ? ' = ' : ' : ', h('code', {}, printType(isAlias ? g.type : this.fold(g.type)))));
      if (inh.error) {
        box.append(h('p', { class: 'muted small' }, `Not available: ${inh.error}.`));
        this.panel.append(box);
        continue;
      }
      const marks = g.defs.map((d) => ({ name: d.name, i: whichInhabitant(d.term, inh.terms, this.defs) }));
      const n = inh.terms.length;
      box.append(h('p', {}, !n ? 'No closed term has this type.'
        : inh.complete ? `${n === 1 ? 'Exactly one term has' : `Exactly ${n} terms have`} this type, up to βη:`
        : inh.infinite ? `Infinitely many terms have this type. The ${n} smallest:`
        : `At least ${n} terms have this type:`));
      if (n) {
        const ol = h('ol', { class: 'inhabitants' });
        for (const [i, t] of inh.terms.entries()) {
          const mine = marks.filter((m) => m.i === i).map((m) => m.name);
          ol.append(h('li', { class: mine.length ? 'picked' : '' }, h('code', {}, print(t)), mine.length ? h('span', { class: 'good small' }, `  ← ${mine.join(', ')}`) : ''));
        }
        box.append(ol);
      }
      for (const m of marks) {
        if (m.i < 0) box.append(h('p', { class: 'small' }, h('strong', {}, m.name), inh.complete
          ? ' is none of these: it must use something outside System F, like eq.'
          : ' is not among those shown.'));
      }
      this.panel.append(box);
    }
    this.panel.append(h('p', { class: 'hint' }, 'Terms are listed in normal form, with every λ the type asks for (η-long). A definition is matched with the term it normalizes to.'));
  }

  // ---------- Unify: constraints, then unification step by step ----------

  private renderUnify() {
    if (!this.program?.main) {
      this.panel.append(h('p', { class: 'hint' }, 'Nothing to infer: end the program with an expression.'));
      return;
    }
    const main = this.program.main.term;
    if (!this.unify) {
      const c = generate(main, globalSchemes(this.checked as MLItem[]));
      this.unify = { c, s: solve(c.constraints) };
      this.unifyPos = 0;
    }
    const { c, s } = this.unify;
    if (c.error) {
      this.panel.append(h('p', { class: 'status bad' }, 'No equations'), h('p', { class: 'hint' }, `${c.error}.`));
      return;
    }
    const n = s.steps.length;
    this.unifyPos = Math.min(this.unifyPos, n);
    const pos = this.unifyPos;
    const btn = (label: string, title: string, to: () => number) => {
      const b = h('button', { title, 'aria-label': title }, label);
      b.addEventListener('click', () => { this.unifyPos = Math.max(0, Math.min(n, to())); this.unifyPick = -1; this.render(); });
      return b;
    };
    this.controls.append(h('div', { class: 'stepper' },
      btn('⏮', 'Start', () => 0), btn('◀', 'Previous step', () => this.unifyPos - 1), btn('▶', 'Next step', () => this.unifyPos + 1), btn('⏭', 'End', () => n),
      h('span', { class: 'counter' }, `step ${pos} / ${n}`)));

    const step = s.steps[pos];
    const pending = step ? step.pending : s.ok ? [] : s.steps[n - 1].pending;
    const subst = step ? step.subst : s.subst;
    const focus: Constraint | undefined = this.unifyPick >= 0 ? c.constraints[this.unifyPick] : step?.eq ?? (s.ok ? undefined : s.failed);
    this.panel.append(termView(main, focus?.path ?? null));
    if (c.hasLet) {
      this.panel.append(h('p', { class: 'hint warn-note' }, '⚠ This tab treats let x = t in u like (λx. u) t: x has one type, the same everywhere. The Types tab uses let-polymorphism.'));
    }
    this.panel.append(h('p', {}, 'The expression has type ', h('code', {}, printType(c.type!)), c.constraints.length
      ? `, where the unknowns are solutions of ${c.constraints.length} equation${c.constraints.length === 1 ? '' : 's'}:`
      : ', with no equations to solve.'));

    // all the equations, where they come from
    const all = h('ol', { class: 'eqs origins' });
    for (const [i, e] of c.constraints.entries()) {
      const li = h('li', { class: i === this.unifyPick ? 'picked' : '' }, h('code', {}, eqText(e)), h('span', { class: 'muted eq-why' }, e.why), h('span', { class: 'rulechain' }, ` (${e.rule})`));
      li.addEventListener('click', () => { this.unifyPick = this.unifyPick === i ? -1 : i; this.render(); });
      all.append(li);
    }
    const unknowns = h('ul', { class: 'eqs' }, ...c.unknowns.map((u) => h('li', {}, h('code', {}, u.name), h('span', { class: 'muted' }, ` ${u.why}`))));
    this.panel.append(all, h('details', { class: 'why' }, h('summary', {}, `The unknowns (${c.unknowns.length})`), unknowns));
    this.panel.append(h('p', { class: 'hint' }, 'Click an equation to see which part of the program it comes from.'));

    // the state of unification
    const left = h('div', {}, h('p', { class: 'termhead' }, 'Equations left'));
    if (pending.length) left.append(h('ol', { class: 'eqs state' }, ...pending.map((e, i) => h('li', { class: i === 0 && step ? 'current' : '' }, h('code', {}, eqText(e))))));
    else left.append(h('p', { class: 'muted' }, 'none'));
    const right = h('div', {}, h('p', { class: 'termhead' }, 'Solution so far'));
    if (subst.length) right.append(h('ul', { class: 'eqs state' }, ...subst.map(([x, T]) => h('li', {}, h('code', {}, `${x} := ${printType(T)}`)))));
    else right.append(h('p', { class: 'muted' }, 'nothing yet'));
    this.panel.append(h('div', { class: 'unify-state' }, left, right));

    if (step) {
      const bad = step.rule === 'Clash' || step.rule === 'Occurs';
      this.panel.append(h('p', { class: 'next-step' }, h('span', { class: 'muted' }, 'next: '), h('code', {}, eqText(step.eq)), '  ',
        h('span', { class: `rulechain${bad ? ' bad' : ''}` }, step.rule), h('br'), step.message));
    } else if (s.ok) {
      const T = solvedType(c, s)!;
      const sch = canonicalScheme({ vars: ftv(T), type: T });
      this.panel.append(h('div', { class: 'outcome' },
        h('p', { class: 'status good' }, 'Solved'),
        h('p', {}, 'Apply the solution to the type of the expression: ', h('code', {}, printType(T)), '.',
          ...(sch.vars.length ? [' The unknowns left can be anything: renamed, the principal type scheme is ', h('code', {}, printScheme(sch)), '.'] : []))));
    } else {
      const f = s.failed!;
      this.panel.append(h('div', { class: 'outcome' },
        h('p', { class: 'status bad' }, 'No solution: the expression has no type'),
        h('p', {}, 'The equation ', h('code', {}, eqText(f)), ` that failed comes from ${f.rule} (${f.why}), at the highlighted part of the program. But all the equations solved before it contributed: the mistake may be elsewhere.`)));
    }
  }

  // ---------- Subtyping: the subsumptions of the program, and S <: T for any two types (chapter 13) ----------

  private renderSubtype() {
    const uses: { label: string; d: SubDerivation }[] = [];
    for (const it of this.checked) {
      for (const u of subsumptions(it.derivation)) {
        uses.push({ label: `${it.name ?? 'the result'}: ${clip(print(u.term))}`, d: u.d });
      }
    }
    const aliases = new Map((this.program?.types ?? []).map((t) => [t.name, t.type]));
    if (uses.length) {
      const pick = this.subPick >= 0 && this.subPick < uses.length ? this.subPick : Math.max(0, uses.findIndex((u) => u.d.ok !== true));
      this.panel.append(h('p', { class: 'termhead' }, `Where this program uses subsumption (${uses.length})`));
      const list = h('ul', { class: 'types-list' });
      for (const [i, u] of uses.entries()) {
        const li = h('li', { class: i === pick ? 'picked' : '' },
          h('code', {}, printType(this.fold(u.d.sub))), h('span', { class: 'j-turn' }, ' <: '), h('code', {}, printType(this.fold(u.d.sup))), ' ',
          u.d.ok === true ? h('span', { class: 'good' }, '✓') : h('span', { class: 'bad' }, '✗'), ' ', h('span', { class: 'muted small' }, u.label));
        li.addEventListener('click', () => { this.subPick = i; this.render(); });
        li.style.cursor = 'pointer';
        list.append(li);
      }
      this.panel.append(list, h('div', { class: 'dt-scroll' }, renderTree(subView(uses[pick].d, false, true, this.fold))));
    } else {
      this.panel.append(h('p', { class: 'hint' }, 'This program never uses subsumption: every term is used at exactly its own type.'));
    }

    // the reader's own question
    const q = this.subQuery;
    const inS = h('input', { type: 'text', value: q.S, 'aria-label': 'The subtype S', spellcheck: 'false' }) as HTMLInputElement;
    const inT = h('input', { type: 'text', value: q.T, 'aria-label': 'The supertype T', spellcheck: 'false' }) as HTMLInputElement;
    const full = h('input', { type: 'checkbox', ...(q.full ? { checked: '' } : {}) }) as HTMLInputElement;
    const out = h('div', {});
    const update = () => {
      q.S = inS.value; q.T = inT.value; q.full = full.checked;
      out.replaceChildren();
      let S: Type, T: Type;
      try { S = parseType(q.S, 'sub', aliases); T = parseType(q.T, 'sub', aliases); } catch (e) {
        if (e instanceof ParseError) { out.append(h('p', { class: 'bad' }, e.message)); return; }
        throw e;
      }
      const d = subtype(S, T, [], { full: q.full });
      out.append(h('p', { class: `status ${d.ok ? 'good' : 'bad'}` }, d.ok === true ? 'S <: T' : d.ok === false ? 'S is not a subtype of T' : 'No answer: the search gave up'));
      out.append(h('div', { class: 'dt-scroll' }, renderTree(subView(d, false, true, this.fold, d.ok === null ? 4 : undefined))));
      if (d.ok === null) out.append(h('p', { class: 'hint' }, 'The derivation is folded after four levels: click ⋯ to unfold it further. Each S-All step checks the body under a bound taken from the right side, and S-TVar replaces a variable by its bound: the questions never get smaller.'));
      const J = join(S, T), M = meet(S, T);
      out.append(h('p', {}, h('span', { class: 'muted' }, 'join S ∨ T: '), h('code', {}, printType(this.fold(J))), h('span', { class: 'muted' }, '   meet S ∧ T: '),
        M ? h('code', {}, printType(this.fold(M))) : h('span', { class: 'muted' }, 'none')));
    };
    inS.addEventListener('input', update);
    inT.addEventListener('input', update);
    full.addEventListener('change', update);
    this.panel.append(h('p', { class: 'termhead' }, 'Ask your own: is S a subtype of T?'),
      h('div', { class: 'subq' }, h('label', {}, 'S ', inS), h('span', { class: 'j-turn' }, '<:'), h('label', {}, 'T ', inT)),
      h('label', { class: 'small' }, full, ' compare ∀ types with the full F<: rule (bounds contravariant)'), out,
      h('p', { class: 'hint' }, 'The rules: S-Refl (a type is a subtype of itself), S-Top (everything is a subtype of Top), S-Arrow (contravariant in the argument, covariant in the result), S-Rcd (width, depth and permutation at once), S-Ref (invariant), S-TVar (a type variable is below its bound), S-All (∀ types). You can use the program’s type abbreviations.'));
    update();
  }

  // ---------- Chapter 14: the program without fold and unfold ----------

  private renderEraseFolds() {
    const prog = this.program!;
    const stripped: Program = { ...prog, defs: prog.defs.map((d) => ({ ...d, term: eraseFolds(d.term) })), main: prog.main && { ...prog.main, term: eraseFolds(prog.main.term) } };
    const types = prog.types ?? [];
    const show = (t: Term) => mapAnnotations(t, this.fold);
    const text = (w: number) => {
      const lines: string[] = [];
      for (const a of types) lines.push(`type ${a.name} = ${printType(foldAliases(a.type, types.filter((b) => b.name !== a.name)))}`);
      for (const d of stripped.defs) lines.push(layout(itemDoc(`let ${d.name} = `, show(d.term)), w));
      lines.push(layout(itemDoc('', show(stripped.main!.term)), w));
      return lines.join(lines.some((l) => l.includes('\n')) ? '\n\n' : '\n');
    };
    const checked = checkProgram(stripped, undefined, { closedTypes: true, recursive: 'equi', aliases: prog.types });
    const bad = checked.find((it) => !it.type);
    const r1 = this.runWith('cbv')!, r2 = run(stripped.main!.term, 'cbv', new Map(stripped.defs.map((d) => [d.name, d.term])), LIMITS);
    const same = print(eraseFolds(r1.final)) === print(r2.final);
    const foldSteps = r1.steps.filter((s) => s.rules[s.rules.length - 1] === 'E-UnfoldFold').length;
    this.panel.append(
      h('p', {}, 'The same program without its folds and unfolds:'),
      fitColumns(h('pre', { class: 'term encoded' }), text),
      bad ? h('p', { class: 'bad' }, `✗ As an equi-recursive program, it is ill typed: ${firstError(bad.derivation)?.error ?? 'type error'}`)
        : h('p', { class: 'good' }, '✓ As an equi-recursive program, it is well typed, with the same types.'),
      h('table', { class: 'strategies' },
        h('thead', {}, h('tr', {}, h('th', {}, ''), h('th', {}, 'Steps'), h('th', {}, 'Result'))),
        h('tbody', {},
          h('tr', {}, h('td', {}, 'with fold'), h('td', { class: 'num' }, String(r1.steps.length)), h('td', {}, h('code', {}, clip(print(r1.final))))),
          h('tr', {}, h('td', {}, 'without'), h('td', { class: 'num' }, String(r2.steps.length)), h('td', {}, h('code', {}, clip(print(r2.final))))))),
      h('p', { class: same ? 'good' : 'bad' }, !same ? '✗ The two results differ.'
        : `✓ Same result${foldSteps ? `, without the ${foldSteps} E-UnfoldFold step${foldSteps === 1 ? '' : 's'}: fold and unfold only move between a type and its unfolding, and do nothing at run time` : ''}.`));
  }

  // ---------- Chapter 14: equivalence of recursive types ----------

  private renderEquiv() {
    const uses: { label: string; d: SubDerivation }[] = [];
    for (const it of this.checked) {
      for (const u of equivalences(it.derivation)) uses.push({ label: `${it.name ?? 'the result'}: ${clip(print(u.term))}`, d: u.d });
    }
    if (this.recMode === 'iso') {
      this.panel.append(h('p', { class: 'hint' }, 'With iso-recursive types, the checker never has to compare a μ type with another type written differently: fold and unfold do every conversion, and types are equal only when they are written the same. Switch to equi-recursive types (above) to see the equivalences the checker has to prove.'));
    } else if (uses.length) {
      const pick = this.eqPick >= 0 && this.eqPick < uses.length ? this.eqPick : Math.max(0, uses.findIndex((u) => u.d.ok !== true));
      this.panel.append(h('p', { class: 'termhead' }, `The equivalences this program relies on (${uses.length})`));
      const list = h('ul', { class: 'types-list' });
      for (const [i, u] of uses.entries()) {
        const li = h('li', { class: i === pick ? 'picked' : '' },
          h('code', {}, printType(this.fold(u.d.sub))), h('span', { class: 'j-turn' }, ' ≡ '), h('code', {}, printType(this.fold(u.d.sup))), ' ',
          u.d.ok === true ? h('span', { class: 'good' }, '✓') : h('span', { class: 'bad' }, '✗'), ' ', h('span', { class: 'muted small' }, u.label));
        li.addEventListener('click', () => { this.eqPick = i; this.render(); });
        li.style.cursor = 'pointer';
        list.append(li);
      }
      this.panel.append(list, h('div', { class: 'dt-scroll' }, renderTree(subView(uses[pick].d, false, true, this.fold))));
    } else {
      this.panel.append(h('p', { class: 'hint' }, 'This program never compares two types written differently: every type is used exactly as it is written.'));
    }

    const aliases = new Map((this.program?.types ?? []).map((t) => [t.name, t.type]));
    const q = this.eqQuery;
    const inS = h('input', { type: 'text', value: q.S, 'aria-label': 'The type S', spellcheck: 'false' }) as HTMLInputElement;
    const inT = h('input', { type: 'text', value: q.T, 'aria-label': 'The type T', spellcheck: 'false' }) as HTMLInputElement;
    const out = h('div', {});
    const update = () => {
      q.S = inS.value; q.T = inT.value;
      out.replaceChildren();
      let S: Type, T: Type;
      try { S = parseType(q.S, 'rec', aliases); T = parseType(q.T, 'rec', aliases); } catch (e) {
        if (e instanceof ParseError) { out.append(h('p', { class: 'bad' }, e.message)); return; }
        throw e;
      }
      const d = equiRec(S, T);
      out.append(h('p', { class: `status ${d.ok ? 'good' : 'bad'}` }, d.ok === true ? 'S ≡ T: the same infinite type' : d.ok === false ? 'S and T are different types' : 'No answer: the search gave up'));
      out.append(h('div', { class: 'dt-scroll' }, renderTree(subView(d, false, true, this.fold))));
      out.append(h('p', {}, h('span', { class: 'muted' }, 'As infinite trees, cut at depth 4:')),
        h('p', {}, h('span', { class: 'muted' }, 'S = '), h('code', {}, printType(unroll(S, 4)))),
        h('p', {}, h('span', { class: 'muted' }, 'T = '), h('code', {}, printType(unroll(T, 4)))));
    };
    inS.addEventListener('input', update);
    inT.addEventListener('input', update);
    this.panel.append(h('p', { class: 'termhead' }, 'Ask your own: are S and T the same type?'),
      h('div', { class: 'subq' }, h('label', {}, 'S ', inS), h('span', { class: 'j-turn' }, '≡'), h('label', {}, 'T ', inT)), out,
      h('p', { class: 'hint' }, 'The rules: Q-Refl (a type written the same way on both sides), Q-MuL and Q-MuR (unfold a μ on the left or the right, and assume the goal while proving the unfolding), Q-Assume (the goal is one of the assumptions: the proof has come back to where it started, which closes a cycle), Q-Arrow, Q-Prod, Q-Sum, Q-Rcd (compare the parts). You can use the program’s type abbreviations, and write μ as mu.'));
    update();
  }

  // ---------- Chapter 15: bidirectional checking ----------

  private checkBidi(prog: Program): ItemResult[] {
    const r = checkProgramBidi(prog, { aliases: prog.types });
    this.casts = r.casts;
    this.elab = elaborate(prog, r.items);
    return r.items;
  }

  private loadButton(label: string, prog: Program): HTMLElement {
    const b = h('button', {}, label);
    b.addEventListener('click', () => { this.editor.setDoc(printProgram(prog, { ascii: true, width: 72 })); this.analyze(); });
    return b;
  }

  private renderAnnotations() {
    const prog = this.program!;
    const show = (T: Type) => printType(this.fold(T));
    const verdicts = annotationVerdicts(prog, { aliases: prog.types });
    if (!verdicts) {
      this.panel.append(h('p', { class: 'status bad' }, 'Ill typed'), h('p', { class: 'hint' }, 'Fix the type errors first: the question is which annotations a well-typed program can do without.'));
      return;
    }
    if (!verdicts.length) {
      this.panel.append(h('p', { class: 'status good' }, 'No annotations at all'), h('p', { class: 'hint' }, 'The checker needs no help with this program: every type is synthesized or pushed in from outside.'));
      return;
    }
    const needed = verdicts.filter((v) => v.needed).length;
    this.panel.append(h('p', { class: 'termhead' }, `${verdicts.length} annotation${verdicts.length === 1 ? '' : 's'}, ${needed} needed`));
    const list = h('ul', { class: 'types-list' });
    for (const v of verdicts) {
      list.append(h('li', {}, h('span', { class: 'ln' }, `line ${v.site.line}`), ' ', h('code', {}, siteText(prog, v.site, show)), ' ',
        v.needed ? h('span', { class: 'bad' }, 'needed') : h('span', { class: 'good' }, 'redundant'),
        v.error ? h('span', { class: 'muted small' }, ` — without it: ${v.error}`) : h('span', { class: 'muted small' }, ' — the checker finds this type in the context')));
    }
    this.panel.append(list);
    const m = minimize(prog, { aliases: prog.types });
    if (m && m.removed) {
      const kept = verdicts.length - m.removed;
      this.panel.append(h('p', { class: 'termhead' }, `With as few annotations as possible (${kept} left)`),
        fitColumns(h('pre', { class: 'term' }), (w) => printProgram(m.program, { width: w })),
        h('div', { class: 'controls' }, this.loadButton('Put it in the editor', m.program)));
      if (m.removed < verdicts.length - needed) {
        this.panel.append(h('p', { class: 'hint' }, `Not every redundant annotation can go: ${verdicts.length - needed} are redundant one at a time, but only ${m.removed} together. An annotation is redundant because another one says the same thing; remove both, and nothing does.`));
      }
    }
    this.panel.append(h('p', { class: 'hint' }, 'An annotation is redundant when the program still checks, with the same types, without it. Signatures and ascriptions push types inward, through the checking rules: a λ checked against a function type, or an injection checked against a sum type, needs no annotation of its own.'));
  }

  private renderElaborate() {
    const prog = this.program!;
    if (!this.elab) {
      this.panel.append(h('p', { class: 'status bad' }, 'Ill typed'), h('p', { class: 'hint' }, 'Only a well-typed program elaborates: fix the type errors first.'));
      return;
    }
    this.panel.append(h('p', {}, 'While it checks, the checker writes down the program it has understood: every λ and every injection annotated, the signatures and ascriptions gone, since every type is now in the term.'),
      fitColumns(h('pre', { class: 'term' }), (w) => printProgram(this.elab!, { width: w })));
    const core = checkProgram(this.elab);
    const ok = core.every((it, i) => it.type && this.checked[i].type && typeEq(it.type, this.checked[i].type!));
    this.panel.append(h('p', { class: ok ? 'good' : 'bad' }, ok
      ? `✓ The checker of chapters 3 and 4, which only synthesizes and needs every annotation, accepts it, with the same types${this.casts.length ? ' (and one more rule, for casts)' : ''}.`
      : '✗ The plain checker rejects the elaborated program (a bug in the elaboration).'));
    if (this.casts.length) {
      this.panel.append(h('p', { class: 'termhead' }, `Casts (${this.casts.length})`));
      const list = h('ul', { class: 'types-list' });
      for (const c of this.casts) list.append(h('li', {}, h('strong', {}, c.label), ' ', h('code', {}, `⟨${printType(this.fold(c.to))} ⇐ ${printType(this.fold(c.from))}⟩`), ' on ', h('code', {}, clip(print(c.term)))));
      this.panel.append(list, h('p', { class: 'hint' }, 'Each cast marks a place where the checker accepted a ? as consistent with a known type, without being able to check it: ⟨B ⇐ A⟩ t checks at run time that the value of t, of type A, fits B. The Run tab runs this program, casts included.'));
    }
    if (prog.defs.some((d) => d.ann) || JSON.stringify(prog).includes('"colon":true')) {
      this.panel.append(h('p', { class: 'hint' }, 'The signatures and ascriptions were only there to tell the checker what to check against: once the types are written on the binders, nothing needs them.'));
    }
  }

  // ---------- Safety: preservation and progress along the run ----------

  private renderSafety() {
    if (!this.program?.main) {
      this.panel.append(h('p', { class: 'hint' }, 'Nothing to run: end the program with an expression.'));
      return;
    }
    const a = audit(this.program, undefined, LIMITS, this.level);
    if (a.verdict === 'ill-typed') {
      this.panel.append(h('p', { class: 'status bad' }, 'Ill typed'),
        h('p', { class: 'hint' }, `${a.error}. Type safety only speaks about well-typed programs: this one may or may not go wrong. Try the Run tab.`));
      return;
    }
    const r = a.run!, T = a.type!;
    const rows = h('tbody');
    const n = r.steps.length, shown = Math.min(n, TRACE_SHOWN);
    for (let k = 0; k <= shown; k++) {
      const t = k === 0 ? this.program.main.term : r.steps[k - 1].after;
      const U = a.types[k];
      const ok = !!U && (this.level === 'sub' ? isSubtype(U, T) : printType(U) === printType(T));
      let text = print(t);
      if (text.length > 110) text = text.slice(0, 107) + '…';
      rows.append(h('tr', {},
        h('td', { class: 'num muted' }, String(k)),
        h('td', { class: 'rulechain' }, k === 0 ? '' : r.steps[k - 1].rules[r.steps[k - 1].rules.length - 1]),
        h('td', {}, h('code', {}, text)),
        h('td', { class: ok ? 'good' : 'bad' }, h('code', {}, ': ' + (U ? printType(U) : '?')), ok ? ' ✓' : ' ✗')));
    }
    if (n > shown) rows.append(h('tr', {}, h('td', {}, ''), h('td', {}, ''), h('td', { class: 'muted' }, `… ${n - shown} more steps`), h('td', {}, '')));
    const table = h('table', { class: 'safety-table' },
      h('thead', {}, h('tr', {}, h('th', {}, '#'), h('th', {}, 'rule'), h('th', {}, 'term'), h('th', {}, 'type'))), rows);

    const pres = a.brokenAt === null
      ? h('p', {}, h('strong', {}, 'Preservation: '), `all ${n + 1} terms have type `, h('code', {}, printType(T)), this.level === 'sub' ? ', or a subtype of it, and the store stays well typed.' : '.')
      : h('p', { class: 'bad' }, h('strong', {}, 'Preservation fails '), `at step ${a.brokenAt}`, a.storeError?.at === a.brokenAt ? `: ${a.storeError.message}.` : '.');
    let prog: HTMLElement;
    if (r.outcome === 'value') {
      prog = h('p', {}, h('strong', {}, 'Progress: '), 'the run ends with a value. As the canonical forms lemma predicts, a value of type ',
        h('code', {}, printType(T)), ` is ${CANONICAL[T.tag]}.`);
    } else if (r.outcome === 'stuck') {
      prog = h('p', { class: 'bad' }, h('strong', {}, 'Progress fails: '), 'the run is stuck.');
    } else {
      prog = h('p', {}, h('strong', {}, 'Progress: '), `every one of the ${n.toLocaleString('en')} terms could take a step; the evaluator gave up before an answer. Safety allows this: it doesn't promise termination.`);
    }
    this.panel.append(h('div', { class: 'outcome' }, pres, prog), h('div', { class: 'table-scroll' }, table));
  }

  // ---------- de Bruijn ----------

  private renderDeBruijn() {
    const rows: [string, Term][] = this.program!.defs.map((d) => [d.name, d.term]);
    if (this.program!.main) rows.push(['the result', this.program!.main.term]);
    const table = h('table', { class: 'debruijn' }, h('thead', {}, h('tr', {}, h('th', {}, ''), h('th', {}, 'with names'), h('th', {}, 'with indices'))));
    const body = h('tbody');
    for (const [name, t] of rows) body.append(h('tr', {}, h('td', {}, h('strong', {}, name)), h('td', {}, h('code', {}, print(t))), h('td', {}, h('code', {}, deBruijn(t)))));
    table.append(body);
    this.panel.append(table, h('p', { class: 'hint' }, 'Each bound variable becomes the number of λs between it and its binder; names of definitions stay as they are.'));
  }
}

customElements.define('tt-lab', Lab);
