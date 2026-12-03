// Lexer and recursive-descent parser for the course's languages.
//
// A program is a sequence of items. An item starts on a line that is not indented;
// indented lines continue the previous item. Items are definitions `let name = term`
// and, last, at most one expression: the program's result.
//
//   -- comments run to the end of the line
//   let twice = \f:Nat->Nat. \x:Nat. f (f x)
//   twice (\n:Nat. succ n) 0

import { type Level, type Term, type Type, Bool, Nat, arrow, app, churchNumeral, freeVars, lam, nat, v } from './syntax';

export class ParseError extends Error {
  constructor(message: string, readonly line: number, readonly col: number) { super(message); }
}

type TokKind = 'ident' | 'num' | 'kw' | 'sym' | 'eof';
interface Token { kind: TokKind; text: string; line: number; col: number }

const CONSTANT_KEYWORDS = ['if', 'then', 'else', 'true', 'false', 'succ', 'pred', 'iszero'];
const KEYWORDS: Record<Level, Set<string>> = {
  arith: new Set(CONSTANT_KEYWORDS),
  untyped: new Set(['let']),
  stlc: new Set(['let', ...CONSTANT_KEYWORDS]),
};

function tokenize(src: string, level: Level): Token[] {
  const toks: Token[] = [];
  const lines = src.split('\n');
  for (let ln = 0; ln < lines.length; ln++) {
    const s = lines[ln];
    let i = 0;
    while (i < s.length) {
      const c = s[i];
      if (c === ' ' || c === '\t' || c === '\r') { i++; continue; }
      if (s.startsWith('--', i)) break;
      const tok = (kind: TokKind, text: string) => { toks.push({ kind, text, line: ln + 1, col: i }); i += text.length; };
      const id = /^[A-Za-z_][A-Za-z0-9_']*[₀-₉]*/.exec(s.slice(i));
      if (id) { tok(KEYWORDS[level].has(id[0]) ? 'kw' : 'ident', id[0]); continue; }
      const num = /^[0-9]+/.exec(s.slice(i));
      if (num) { tok('num', num[0]); continue; }
      if (s.startsWith('->', i)) { tok('sym', '->'); continue; }
      if ('\\λ.():=→'.includes(c)) { tok('sym', c === 'λ' ? '\\' : c === '→' ? '->' : c); continue; }
      throw new ParseError(`unexpected character '${c}'`, ln + 1, i);
    }
  }
  return toks;
}

class Parser {
  i = 0;
  constructor(private toks: Token[], private level: Level, private end: Token) {}

  peek(): Token { return this.toks[this.i] ?? this.end; }
  next(): Token { return this.toks[this.i++] ?? this.end; }
  private is(text: string): boolean { const t = this.peek(); return (t.kind === 'sym' || t.kind === 'kw') && t.text === text; }
  fail(msg: string, t = this.peek()): never { throw new ParseError(msg, t.line, t.col); }
  expect(text: string, what = `'${text}'`): Token {
    if (!this.is(text)) this.fail(`expected ${what}, found ${describe(this.peek())}`);
    return this.next();
  }
  atEnd() { return this.peek().kind === 'eof'; }

  ident(what = 'a name'): string {
    const t = this.peek();
    if (t.kind !== 'ident') this.fail(`expected ${what}, found ${describe(t)}`);
    this.next();
    return t.text;
  }

  // type := atype ('->' type)?
  type(): Type {
    const left = this.atype();
    if (this.is('->')) { this.next(); return arrow(left, this.type()); }
    return left;
  }
  private atype(): Type {
    const t = this.peek();
    if (this.is('(')) { this.next(); const ty = this.type(); this.expect(')'); return ty; }
    if (t.kind === 'ident' && t.text === 'Bool') { this.next(); return Bool; }
    if (t.kind === 'ident' && t.text === 'Nat') { this.next(); return Nat; }
    if (t.kind === 'ident') this.fail(`unknown type '${t.text}' (the types are Bool, Nat and T -> U)`);
    return this.fail(`expected a type, found ${describe(t)}`);
  }

  // term := λ binders . term | if term then term else term | application
  term(): Term {
    if (this.is('\\')) return this.lambda();
    if (this.is('if')) return this.ifThenElse();
    return this.application();
  }

  private lambda(): Term {
    const lt = this.next();
    if (this.level === 'arith') this.fail('the arithmetic language has no functions', lt);
    const binders: { name: string; ann: Type | null }[] = [];
    if (this.is('(')) {
      while (this.is('(')) {
        this.next();
        const names: string[] = [];
        while (this.peek().kind === 'ident') names.push(this.ident());
        if (names.length === 0) this.fail('expected a parameter name');
        this.expect(':', "':' and a type");
        const ann = this.type();
        this.expect(')');
        for (const name of names) binders.push({ name, ann });
      }
    } else {
      const names: string[] = [this.ident('a parameter name')];
      while (this.peek().kind === 'ident') names.push(this.ident());
      let ann: Type | null = null;
      if (this.is(':')) {
        const colon = this.next();
        if (this.level === 'untyped') this.fail('the untyped λ-calculus has no type annotations', colon);
        ann = this.type();
      }
      for (const name of names) binders.push({ name, ann });
    }
    this.expect('.', "'.' after the parameters");
    const body = this.term();
    return binders.reduceRight<Term>((b, { name, ann }) => lam(name, b, ann), body);
  }

  private ifThenElse(): Term {
    this.next();
    const cond = this.term();
    this.expect('then', "'then'");
    const then = this.term();
    this.expect('else', "'else'");
    const els = this.term();
    return { tag: 'If', cond, then, else: els };
  }

  private application(): Term {
    let t = this.atom();
    for (;;) {
      if (this.startsAtom()) t = app(t, this.atom());
      else if (this.is('\\') || this.is('if')) return app(t, this.term()); // f λx. x  ≡  f (λx. x)
      else return t;
    }
  }

  private startsAtom(): boolean {
    const t = this.peek();
    if (t.kind === 'ident' || t.kind === 'num') return true;
    return ['(', 'true', 'false', 'succ', 'pred', 'iszero'].some((k) => this.is(k));
  }

  private atom(): Term {
    const t = this.peek();
    if (t.kind === 'ident') {
      if (this.level === 'arith') this.fail(`the arithmetic language has no variables ('${t.text}')`);
      this.next();
      return v(t.text);
    }
    if (t.kind === 'num') {
      this.next();
      const n = Number(t.text);
      if (n > 500) this.fail('numbers above 500 are not supported', t);
      return this.level === 'untyped' ? churchNumeral(n) : nat(n);
    }
    if (this.is('(')) { this.next(); const e = this.term(); this.expect(')'); return e; }
    if (this.is('true')) { this.next(); return { tag: 'True' }; }
    if (this.is('false')) { this.next(); return { tag: 'False' }; }
    for (const [kw, tag] of [['succ', 'Succ'], ['pred', 'Pred'], ['iszero', 'IsZero']] as const) {
      if (this.is(kw)) {
        this.next();
        if (!this.startsAtom()) this.fail(`'${kw}' needs an argument`);
        return { tag, arg: this.atom() };
      }
    }
    return this.fail(`expected a term, found ${describe(t)}`);
  }
}

function describe(t: Token): string {
  return t.kind === 'eof' ? 'the end of the input' : `'${t.text}'`;
}

export interface Def { name: string; term: Term; line: number }
export interface Program {
  defs: Def[];
  main: { term: Term; line: number } | null;
}

/** Parse a whole program. Throws `ParseError`. */
export function parseProgram(src: string, level: Level): Program {
  const toks = tokenize(src, level);
  // Group tokens into items: an item starts with the first token of a non-indented line.
  const items: Token[][] = [];
  let lastLine = 0;
  for (const t of toks) {
    if (t.line !== lastLine && t.col === 0) items.push([]);
    if (items.length === 0) throw new ParseError('the first line of a program must not be indented', t.line, t.col);
    items[items.length - 1].push(t);
    lastLine = t.line;
  }

  const prog: Program = { defs: [], main: null };
  const defined = new Set<string>();
  for (const [k, item] of items.entries()) {
    const last = item[item.length - 1];
    const end: Token = { kind: 'eof', text: '', line: last.line, col: last.col + last.text.length };
    const p = new Parser(item, level, end);
    const first = item[0];
    if (first.kind === 'kw' && first.text === 'let') {
      p.next();
      const name = p.ident('a name to define');
      p.expect('=', "'='");
      const term = p.term();
      if (!p.atEnd()) p.fail(`unexpected ${describe(p.peek())}`);
      if (defined.has(name)) throw new ParseError(`'${name}' is already defined`, first.line, first.col);
      checkScope(term, defined, first.line);
      prog.defs.push({ name, term, line: first.line });
      defined.add(name);
    } else {
      if (level !== 'arith' && k !== items.length - 1) {
        throw new ParseError('only the last item of a program can be an expression (did you forget to indent a line, or to write let?)', first.line, first.col);
      }
      if (level === 'arith' && items.length > 1) {
        throw new ParseError('a program in this language is a single expression (indent continuation lines)', items[1][0].line, 0);
      }
      const term = p.term();
      if (!p.atEnd()) p.fail(`unexpected ${describe(p.peek())}`);
      checkScope(term, defined, first.line);
      prog.main = { term, line: first.line };
    }
  }
  return prog;
}

function checkScope(t: Term, defined: Set<string>, line: number) {
  for (const x of freeVars(t)) {
    if (!defined.has(x)) throw new ParseError(`'${x}' is not defined`, line, 0);
  }
}

/** Parse a single term (no definitions). Throws `ParseError`. */
export function parseTerm(src: string, level: Level): Term {
  const prog = parseProgram(src.replace(/\n/g, ' '), level);
  if (!prog.main || prog.defs.length) throw new ParseError('expected a single term', 1, 0);
  return prog.main.term;
}

/** Parse a type. Throws `ParseError`. */
export function parseType(src: string): Type {
  const toks = tokenize(src, 'stlc');
  const end: Token = { kind: 'eof', text: '', line: 1, col: src.length };
  const p = new Parser(toks, 'stlc', end);
  const t = p.type();
  if (!p.atEnd()) throw new ParseError(`unexpected ${describe(toks[p.i])}`, 1, toks[p.i].col);
  return t;
}

export type ParseResult = { ok: true; program: Program } | { ok: false; error: ParseError };

export function tryParse(src: string, level: Level): ParseResult {
  try {
    return { ok: true, program: parseProgram(src, level) };
  } catch (e) {
    if (e instanceof ParseError) return { ok: false, error: e };
    throw e;
  }
}
