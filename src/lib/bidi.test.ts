import { describe, expect, it } from 'vitest';
import { annotationSites, annotationVerdicts, castsIn, checkProgramBidi, elaborate, minimize, printProgram } from './bidi';
import { consistent, ground } from './consistency';
import { run } from './eval';
import { EXAMPLES, exampleById } from './examples';
import { parseProgram, parseTerm, parseType, tryParse } from './parser';
import { print, printType } from './print';
import { type Derivation, checkProgram, firstError } from './typecheck';

const parse = (src: string) => parseProgram(src, 'bidi');
const check = (src: string) => { const p = parse(src); return checkProgramBidi(p, { aliases: p.types }); };
const typeOf = (src: string) => {
  const items = check(src).items, bad = items.find((it) => !it.type), it = items.at(-1)!;
  return bad ? `error: ${firstError(bad.derivation)?.error}` : printType(it.type!);
};
const rules = (d: Derivation, out: string[] = []): string[] => { out.push(d.rule); d.premises.forEach((p) => rules(p, out)); return out; };
const runEx = (id: string) => {
  const p = parse(exampleById(id)!.source);
  const e = elaborate(p, checkProgramBidi(p).items)!;
  return run(e.main!.term, 'cbv', new Map(e.defs.map((d) => [d.name, d.term])));
};

describe('chapter 15: bidirectional type checking', () => {
  it('parses unannotated λs and injections, ascriptions, signatures and ?', () => {
    expect(print(parseTerm('(\\x. x : Nat -> Nat)', 'bidi'))).toBe('(λx. x : Nat → Nat)');
    expect(print(parseTerm('inl 0', 'bidi'))).toBe('inl 0');
    expect(printType(parseType('? -> Nat', 'bidi'))).toBe('? → Nat');
    const p = parse('let f : Nat -> Nat = \\x. x\nf 1');
    expect(p.defs[0].ann && printType(p.defs[0].ann)).toBe('Nat → Nat');
    expect(printProgram(p, { ascii: true })).toBe('let f : Nat -> Nat = \\x. x\nf 1');
  });

  it('checks introductions and synthesizes eliminations', () => {
    const r = check('let f : Nat -> Nat = \\x. succ x\nf 1');
    const d = r.items[0].derivation;
    expect(d.mode).toBe('⇐');
    expect(d.rule).toBe('Abs⇐');
    // succ x synthesizes, and its argument is checked: x switches modes through Sub⇐
    expect(rules(d)).toEqual(['Abs⇐', 'Sub⇐', 'Succ⇒', 'Sub⇐', 'Var⇒']);
    expect(r.items[1].derivation.rule).toBe('App⇒');
    expect(typeOf('(\\f. f 0 : (Nat -> Bool) -> Bool) (\\n. iszero n)')).toBe('Bool');
    expect(typeOf('let p : Nat * (Unit + Bool) = (0, inr true)\np')).toBe('Nat × (Unit + Bool)');
  });

  it('says where an annotation is missing, and why', () => {
    expect(typeOf('(\\x. succ x) 41')).toMatch(/the function of an application/);
    expect(typeOf('\\x. x')).toMatch(/result of the program/);
    expect(typeOf('let f = \\x. x\nf')).toMatch(/let f : T = …/);
    expect(typeOf('inl 0')).toMatch(/\(inl t : T \+ U\)/);
    expect(typeOf('let x : Nat = \\y. y\nx')).toMatch(/not a function type/);
    // the error is at the branch, not at the if
    const d = check(exampleById('bd-error-bad')!.source).items[0].derivation;
    expect(print(firstError(d)!.term)).toBe('true');
    expect(firstError(d)!.error).toBe('true has type Bool, but it is checked against Nat');
  });

  it('every example checks as intended, elaborates to a program the plain checker accepts, and runs', () => {
    for (const e of EXAMPLES.filter((e) => e.level === 'bidi')) {
      const p = parse(e.source);
      const r = checkProgramBidi(p);
      const ok = r.items.every((it) => it.type);
      expect(ok, e.id).toBe(!e.id.endsWith('-bad'));
      if (!ok) continue;
      const el = elaborate(p, r.items)!;
      const core = checkProgram(el);
      core.forEach((it, i) => expect(it.type && printType(it.type), `${e.id} ${it.name}`).toBe(printType(r.items[i].type!)));
      // the elaborated program has every annotation, and casts only where ? met a known type
      expect(annotationSites(el).every((s) => s.kind === 'parameter' || s.kind === 'injection'), e.id).toBe(true);
      expect(r.casts.length, e.id).toBe(el.defs.concat(el.main ? [{ ...el.main, name: '' }] : []).flatMap((d) => castsIn(d.term)).length);
    }
    expect(print(runEx('bd-twice').final)).toBe('7');
    expect(print(runEx('bd-chapter4').final)).toBe('6');
    expect(print(runEx('bd-ascribe').final)).toBe('true');
    expect(print(runEx('bd-sums').final)).toBe('5');
    expect(print(runEx('bd-records').final)).toBe('(0, false)');
    expect(print(runEx('bd-gradual').final)).toBe('(42, false)');
    expect(print(runEx('bd-wrap').final)).toBe('5');
  });

  it('finds the annotations a program can do without', () => {
    const p = parse(exampleById('bd-chapter4')!.source);
    const v = annotationVerdicts(p)!;
    expect(v.map((x) => x.needed)).toEqual([true, true, true, true, true, false, false]);
    expect(printProgram(minimize(p)!.program, { ascii: true })).toMatch(/twice \(compose \(\\n\. succ n\) \(\\n\. succ \(succ n\)\)\) 0$/);
    // each of these three annotations is redundant alone, but one of them must stay
    const q = parse('let f : Nat -> Nat = (\\x:Nat. x : Nat -> Nat)\nf 1');
    expect(annotationVerdicts(q)!.every((x) => !x.needed)).toBe(true);
    const m = minimize(q)!;
    expect(m.removed).toBe(2);
    expect(annotationSites(m.program).length).toBe(1);
    expect(annotationVerdicts(parse(exampleById('bd-twice')!.source))!.every((x) => x.needed)).toBe(true);
  });

  it('gradual typing: consistency, casts and blame', () => {
    const T = (s: string) => parseType(s, 'bidi');
    expect(consistent(T('Nat -> ?'), T('? -> Bool'))).toBe(true);
    expect(consistent(T('Nat'), T('?')) && consistent(T('?'), T('Bool'))).toBe(true);
    expect(consistent(T('Nat'), T('Bool'))).toBe(false); // not transitive
    expect(consistent(T('Nat -> Nat'), T('Bool -> ?'))).toBe(false);
    expect(printType(ground(T('Nat -> Bool')))).toBe('? → ?');
    // ? does not turn off checking where the types are known
    expect(typeOf('let f = \\x:?. succ true\nf')).toMatch(/true has type Bool, but it is checked against Nat/);
    expect(typeOf('let f : ? -> Nat = \\x. x\nf')).toBe('? → Nat');
    expect(typeOf('let f : ? -> Nat = \\x. iszero x\nf')).toMatch(/Bool, but it is checked against Nat/);
    expect(typeOf('let f = \\x:?. x.l\nf')).toMatch(/fields are unknown/);
    const b = runEx('bd-blame');
    expect(b.outcome).toBe('blame');
    expect(print(b.final)).toBe('blame ℓ1');
    expect(b.steps.map((s) => s.rules.at(-1))).toContain('E-CastFail');
    // a function of the wrong type fails when it is called, and the cast on the argument is blamed
    const w = parse('let apply : ? -> Nat -> Nat = \\f. \\n. f n\napply (\\b:Bool. b) 3');
    const r = checkProgramBidi(w);
    expect(r.items.every((it) => it.type)).toBe(true);
    const e = elaborate(w, r.items)!;
    const out = run(e.main!.term, 'cbv', new Map(e.defs.map((d) => [d.name, d.term])));
    expect(out.outcome).toBe('blame');
    const blamed = r.casts.find((c) => out.final.tag === 'Blame' && c.label === out.final.label)!;
    expect(print(blamed.term)).toBe('λb:Bool. b');
  });
});

describe('printing programs on several lines', () => {
  it('lays a program out to a width, and the layout parses back to the same program', () => {
    let multiline = 0;
    for (const e of EXAMPLES) {
      const r = tryParse(e.source, e.level);
      if (!r.ok) continue;
      const flat = printProgram(r.program, { ascii: true });
      for (const width of [30, 60]) {
        const text = printProgram(r.program, { ascii: true, width });
        if (text.includes('\n  ')) multiline++;
        const back = tryParse(text, e.level);
        expect(back.ok, `${e.id} at ${width}:\n${text}`).toBe(true);
        if (back.ok) expect(printProgram(back.program, { ascii: true }), e.id).toBe(flat);
      }
    }
    expect(multiline).toBeGreaterThan(10);
  });

  it('breaks an if into an else-if chain, and a case into its branches', () => {
    const p = parse(exampleById('bd-sums')!.source);
    const r = checkProgramBidi(p);
    const text = printProgram(elaborate(p, r.items)!, { width: 60 });
    expect(text).toContain('\n  else if iszero (pred n)');
    expect(text).toMatch(/ of\n( +)inl u ⇒ .*\n +\| inr m ⇒/);
    expect(text.split('\n').filter((l) => /^ *(\| )?in[lr] /.test(l)).map((l) => l.indexOf('in'))).toEqual([6, 6]);
  });
});
