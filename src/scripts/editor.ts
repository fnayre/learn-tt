// A small CodeMirror 6 editor for the course's languages, with end-of-line annotations and line highlights.

import { minimalSetup } from 'codemirror';
import { EditorView, Decoration, WidgetType, lineNumbers, keymap, type DecorationSet } from '@codemirror/view';
import { EditorState, StateEffect, StateField, RangeSetBuilder } from '@codemirror/state';
import { StreamLanguage, HighlightStyle, syntaxHighlighting } from '@codemirror/language';
import { indentWithTab } from '@codemirror/commands';
import { tags as t } from '@lezer/highlight';
import { keywordsOf } from '../lib/parser';
import type { Level } from '../lib/syntax';

// The course's languages: `--` comments, λ written \ or λ, types Bool, Nat, Unit.
// Keywords depend on the level: in the untyped level, `true`, `if`, `succ`… are ordinary names.
/** A language outside the Level family (chapter 16 on): its keywords, and which words are type names. */
export interface LanguageSpec {
  keywords: ReadonlySet<string>;
  isType: (word: string) => boolean;
  /** How comments start (default `--`). */
  lineComment?: string;
  /** Rust-style lifetimes ('a), shown as types. */
  lifetimes?: boolean;
}

const language = (level: Level, spec?: LanguageSpec) => StreamLanguage.define<null>({
  token(stream) {
    if (spec) {
      if (stream.eatSpace()) return null;
      if (stream.match(spec.lineComment ?? '--')) { stream.skipToEnd(); return 'comment'; }
      if (spec.lifetimes && stream.match(/^'[a-z][A-Za-z0-9_]*/)) return 'typeName';
      const w = stream.match(/^[A-Za-z_][A-Za-z0-9_']*/) as RegExpMatchArray | null;
      if (w) return spec.keywords.has(w[0]) && !spec.isType(w[0]) ? 'keyword' : spec.isType(w[0]) ? 'typeName' : 'variableName';
      if (stream.match(/^[0-9]+/)) return 'number';
      if (stream.match(/^(->|→|=>|⇒|[\\λ.:=*×|,∀∃&])/)) return 'operator';
      stream.next();
      return null;
    }
    if (stream.eatSpace()) return null;
    if (stream.match('--')) { stream.skipToEnd(); return 'comment'; }
    if (level === 'ml' && stream.match(/^'[a-z][A-Za-z0-9_]*/)) return 'typeName';
    const word = stream.match(/^[A-Za-z_][A-Za-z0-9_']*/) as RegExpMatchArray | null;
    if (word) {
      if (keywordsOf(level).has(word[0])) return 'keyword';
      if (level === 'logic' || level === 'control' || level === 'systemf' || level === 'fomega' || level === 'sub' || level === 'rec' || level === 'bidi' ?  /^[A-Z]/.test(word[0]) : level !== 'untyped' && /^(Bool|Nat|Unit)$/.test(word[0])) return 'typeName';
      return 'variableName';
    }
    if (stream.match(/^[0-9]+/)) return 'number';
    if (stream.match(/^(->|→|=>|⇒|<:|:=|\/\\|\\\/|[\\λΛ∀μ.:=*×+|,{}~¬∧∨[\]!≤])/)) return 'operator';
    if ((level === 'logic' || level === 'control') && stream.match(/^[⊥⊤]/)) return 'typeName';
    if (level === 'bidi' && stream.match('?')) return 'typeName';
    stream.next();
    return null;
  },
});

const highlight = HighlightStyle.define([
  { tag: t.keyword, color: 'var(--insight)', fontWeight: '600' },
  { tag: t.number, color: 'var(--warn)' },
  { tag: t.comment, color: 'var(--muted)', fontStyle: 'italic' },
  { tag: t.operator, color: 'var(--accent)' },
  { tag: t.variableName, color: 'var(--text)' },
  { tag: t.typeName, color: 'var(--ok)' },
]);

export interface Annotation { text: string; cls?: string; title?: string }

class AnnotationWidget extends WidgetType {
  constructor(readonly a: Annotation) { super(); }
  eq(o: AnnotationWidget) { return o.a.text === this.a.text && o.a.cls === this.a.cls; }
  toDOM() {
    const span = document.createElement('span');
    span.className = `cm-annot ${this.a.cls ?? ''}`;
    span.textContent = this.a.text;
    if (this.a.title) span.title = this.a.title;
    return span;
  }
  ignoreEvent() { return true; }
}

interface Decor { annotations: Map<number, Annotation>; lineClasses: Map<number, string> }
const setDecor = StateEffect.define<Decor>();

const decorField = StateField.define<DecorationSet>({
  create: () => Decoration.none,
  update(deco, tr) {
    deco = deco.map(tr.changes);
    for (const e of tr.effects) {
      if (!e.is(setDecor)) continue;
      const doc = tr.state.doc;
      const b = new RangeSetBuilder<Decoration>();
      for (let ln = 1; ln <= doc.lines; ln++) {
        const line = doc.line(ln);
        const cls = e.value.lineClasses.get(ln);
        if (cls) b.add(line.from, line.from, Decoration.line({ class: cls }));
        const a = e.value.annotations.get(ln);
        if (a) b.add(line.to, line.to, Decoration.widget({ widget: new AnnotationWidget(a), side: 1 }));
      }
      deco = b.finish();
    }
    return deco;
  },
  provide: (f) => EditorView.decorations.from(f),
});

const theme = EditorView.theme({
  '&': { fontSize: '14.5px', background: 'var(--surface)', color: 'var(--text)' },
  '.cm-content': { fontFamily: 'var(--mono)', padding: '10px 0', caretColor: 'var(--text)', fontVariantLigatures: 'none' },
  '.cm-scroller': { fontFamily: 'var(--mono)' },
  '.cm-gutters': { background: 'var(--bg-soft)', color: 'var(--muted)', border: 'none', borderRight: '1px solid var(--border)' },
  '.cm-activeLine': { background: 'transparent' },
  '&.cm-focused': { outline: 'none' },
  '.cm-cursor': { borderLeftColor: 'var(--text)' },
  '.cm-selectionBackground, &.cm-focused .cm-selectionBackground': { background: 'var(--accent-soft) !important' },
});

export function createEditor(parent: HTMLElement, doc: string, onChange: (doc: string) => void, opts: { level?: Level; spec?: LanguageSpec } = {}) {
  const view = new EditorView({
    parent,
    state: EditorState.create({
      doc,
      extensions: [
        minimalSetup,
        lineNumbers(),
        keymap.of([indentWithTab]),
        language(opts.level ?? 'stlc', opts.spec),
        syntaxHighlighting(highlight),
        decorField,
        theme,
        EditorView.updateListener.of((u) => { if (u.docChanged) onChange(u.state.doc.toString()); }),
      ],
    }),
  });
  return {
    view,
    getDoc: () => view.state.doc.toString(),
    setDoc: (text: string) => view.dispatch({ changes: { from: 0, to: view.state.doc.length, insert: text } }),
    decorate: (annotations: Map<number, Annotation>, lineClasses: Map<number, string> = new Map()) =>
      view.dispatch({ effects: setDecor.of({ annotations, lineClasses }) }),
  };
}
