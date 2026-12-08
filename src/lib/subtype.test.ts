import { describe, expect, it } from 'vitest';
import { SUB_BUGS } from './bugs';
import { run } from './eval';
import { parseProgram, parseTerm, parseType } from './parser';
import { print, printType } from './print';
import { audit } from './soundness';
import { annotateRefs, checkProgramSub, deriveSub, firstSubError, join, meet, subsumptions, subtype } from './subtype';
import { firstError } from './typecheck';
import type { Type } from './syntax';

const ty = (s: string) => parseType(s, 'sub');
const sub = (s: string, t: string, full = false) => subtype(ty(s), ty(t), [], { full }).ok;
const typeOf = (src: string) => {
  const items = checkProgramSub(parseProgram(src, 'sub'));
  const last = items[items.length - 1];
  return last.type ? printType(last.type) : `error: ${firstError(last.derivation)?.error}`;
};
const runSub = (src: string) => {
  const p = parseProgram(src, 'sub');
  const ap = annotateRefs(p, checkProgramSub(p));
  return run(ap.main!.term, 'cbv', new Map(ap.defs.map((d) => [d.name, d.term])));
};

describe('chapter 13: subtyping', () => {
  it('parses and prints the new syntax', () => {
    expect(printType(ty('forall X <: {x: Nat}. X -> Ref X'))).toBe('∀X <: {x: Nat}. X → Ref X');
    expect(printType(ty('Ref (Nat -> Top)'))).toBe('Ref (Nat → Top)');
    expect(printType(ty('forall X Y. X -> Y'))).toBe('∀X Y. X → Y');
    expect(print(parseTerm('\\r:Ref Nat. r := succ !r', 'sub'))).toBe('λr:Ref Nat. r := succ !r');
    expect(print(parseTerm('f {x = 1} as {x: Nat}', 'sub', { open: true }))).toBe('f {x = 1} as {x: Nat}');
    expect(print(parseTerm('/\\X <: {a: Bool}. \\x:X. x.a', 'sub'))).toBe('ΛX <: {a: Bool}. λx:X. x.a');
    expect(print(parseTerm('g (ref 0) [Nat]', 'sub', { open: true }))).toBe('g (ref 0) [Nat]');
  });

  it('decides width, depth and permutation for records', () => {
    expect(sub('{x: Nat, y: Nat}', '{x: Nat}')).toBe(true);
    expect(sub('{x: Nat}', '{x: Nat, y: Nat}')).toBe(false);
    expect(sub('{y: Bool, x: Nat}', '{x: Nat, y: Bool}')).toBe(true);
    expect(sub('{p: {x: Nat, y: Nat}}', '{p: {x: Nat}}')).toBe(true);
    expect(sub('{x: Nat}', 'Top')).toBe(true);
    expect(sub('Top', '{}')).toBe(false);
    expect(sub('{x: Nat}', '{}')).toBe(true);
  });

  it('functions are contravariant on the left, covariant on the right; references invariant', () => {
    expect(sub('{x: Nat} -> {x: Nat, y: Nat}', '{x: Nat, y: Nat} -> {x: Nat}')).toBe(true);
    expect(sub('{x: Nat, y: Nat} -> Nat', '{x: Nat} -> Nat')).toBe(false);
    expect(sub('Ref {x: Nat, y: Nat}', 'Ref {x: Nat}')).toBe(false);
    expect(sub('Ref {x: Nat}', 'Ref {x: Nat}')).toBe(true);
    expect(sub('Ref {x: Nat, y: Nat}', 'Top')).toBe(true);
    const d = subtype(ty('Ref {x: Nat, y: Nat}'), ty('Ref {x: Nat}'));
    expect(firstSubError(d)?.error).toMatch(/has no field y/);
  });

  it('bounded quantification: kernel and full rules', () => {
    expect(sub('forall X <: {a: Nat}. X -> Nat', 'forall Y <: {a: Nat}. Y -> Top')).toBe(true);
    // the kernel rule needs equal bounds; the full rule compares them contravariantly
    expect(sub('forall X <: {a: Nat}. X -> Nat', 'forall X <: {a: Nat, b: Bool}. X -> Nat')).toBe(false);
    expect(sub('forall X <: {a: Nat}. X -> Nat', 'forall X <: {a: Nat, b: Bool}. X -> Nat', true)).toBe(true);
    expect(sub('forall X. X -> X', 'forall X. X -> Top')).toBe(true);
  });

  it("the full rule's search can run forever (Ghelli's example)", () => {
    // ¬S = ∀Z <: S. Z ;  T = ∀X0. ¬(∀X1 <: X0. ¬X1)
    const T = 'forall X0. forall W <: (forall X1 <: X0. forall Z <: X1. Z). W';
    const S = `forall X0 <: ${T}. X0`, U = `forall X0 <: ${T}. forall X1 <: X0. forall Z <: X1. Z`;
    expect(subtype(ty(S), ty(U), [], { full: true }).ok).toBe(null);
    expect(subtype(ty(S), ty(U), [], { full: false }).ok).toBe(false);
  });

  it('joins and meets', () => {
    const j = (a: string, b: string) => printType(join(ty(a), ty(b)));
    const m = (a: string, b: string) => { const r = meet(ty(a), ty(b)); return r ? printType(r) : null; };
    expect(j('{x: Nat, y: Bool}', '{x: Nat, z: Unit}')).toBe('{x: Nat}');
    expect(j('Bool', 'Nat')).toBe('Top');
    expect(j('{a: {x: Nat, y: Nat}}', '{a: {x: Nat, z: Nat}}')).toBe('{a: {x: Nat}}');
    expect(j('{x: Nat} -> Nat', '{y: Nat} -> Nat')).toBe('{x: Nat, y: Nat} → Nat');
    expect(m('{x: Nat}', '{y: Bool}')).toBe('{x: Nat, y: Bool}');
    expect(m('{x: Nat}', '{x: Bool}')).toBe(null);
    expect(j('{x: Nat} -> Nat', '{x: Bool} -> Nat')).toBe('Top');
  });

  it('type checks with subsumption, and shows T-Sub in the derivation', () => {
    expect(typeOf('let getx = \\p:{x: Nat}. p.x\ngetx {x = 1, y = true}')).toBe('Nat');
    expect(typeOf('if true then {x = 1, y = 2} else {x = 3, z = unit}')).toBe('{x: Nat}');
    expect(typeOf('(\\p:{x: Nat, y: Nat}. p.y) {x = 1}')).toMatch(/^error: .*no field y/);
    expect(typeOf('{x = 1, y = 2} as {x: Nat}')).toBe('{x: Nat}');
    expect(typeOf('(/\\X <: {x: Nat}. \\p:X. succ p.x) [{x: Nat, y: Bool}] {x = 1, y = true}')).toBe('Nat');
    expect(typeOf('(/\\X <: {x: Nat}. \\p:X. p) [Bool]')).toMatch(/not a subtype/);
    expect(typeOf('let r = ref {x = 1, y = 2} in r as Ref {x: Nat}')).toMatch(/^error/);
    const d = deriveSub(parseTerm('(\\p:{x: Nat}. p.x) {x = 1, y = true}', 'sub'));
    expect(d.premises[1].rule).toBe('T-Sub');
    expect(subsumptions(d).map((s) => s.d.rule)).toEqual(['S-Rcd']);
  });

  it('prints a projection of a dereference with parentheses', () => {
    expect(print(parseTerm('(!r).y', 'sub', { open: true }))).toBe('(!r).y');
    expect(print(parseTerm('!r.y', 'sub', { open: true }))).toBe('!r.y');
  });

  it('runs references with a store', () => {
    const r = runSub('let c = ref 0 in\n  let u = c := succ !c in\n  let w = c := succ !c in\n  !c');
    expect(r.outcome).toBe('value');
    expect(print(r.final)).toBe('2');
    expect(r.store?.map((v) => print(v))).toEqual(['2']);
    expect(r.steps.some((s) => s.rules.includes('E-RefV'))).toBe(true);
  });

  it('every chapter 13 example parses and type-checks as intended', async () => {
    const { EXAMPLES } = await import('./examples');
    for (const e of EXAMPLES.filter((e) => e.level === 'sub')) {
      const items = checkProgramSub(parseProgram(e.source, 'sub'));
      const ok = items.every((it) => it.type);
      expect(ok, e.id).toBe(!e.id.includes('-bad'));
    }
  });

  it('the real rules are safe on the unsound rules’ counterexamples, and each wrong rule breaks', () => {
    for (const b of SUB_BUGS) {
      if (!b.counterexample) continue;
      const p = parseProgram(b.counterexample, 'sub');
      expect(audit(p, new Set(), undefined, 'sub').verdict, b.id).toBe('ill-typed');
      const a = audit(p, new Set([b.id]), undefined, 'sub');
      expect(a.verdict, b.id).toBe(b.breaks);
    }
  });

  it('covariant references break the store too (Java’s ArrayStoreException)', () => {
    const b = SUB_BUGS.find((b) => b.id === 'ref-covariant')!;
    const a = audit(parseProgram(b.counterexample!, 'sub'), new Set([b.id]), undefined, 'sub');
    expect(a.storeError?.message).toMatch(/l₀ has type \{x: Nat, y: Nat\}/);
    expect(a.run?.outcome).toBe('stuck');
  });

  it('safe wrong rules stay safe on some programs', () => {
    const src = 'let p = if true then {x = 1, y = 2} else {x = 3}\n(\\q:{x: Nat}. q.x) p';
    for (const id of ['arrow-invariant', 'if-top'] as const) {
      const a = audit(parseProgram(src, 'sub'), new Set([id]), undefined, 'sub');
      expect(['safe', 'ill-typed']).toContain(a.verdict);
    }
  });
});



describe('chapter 13 examples', () => {
  it('run as described', async () => {
    const { exampleById } = await import('./examples');
    const runEx = (id: string) => runSub(exampleById(id)!.source);
    expect(print(runEx('sb-points').final)).toBe('3');
    expect(print(runEx('sb-depth').final)).toBe('1');
    expect(print(runEx('sb-arrow').final)).toBe('3');
    expect(print(runEx('sb-join').final)).toBe('5');
    expect(print(runEx('sb-counter').final)).toBe('2');
    expect(print(runEx('sb-alias').final)).toBe('5');
    expect(print(runEx('sb-bounded').final)).toBe('{a = true, b = true}');
    expect(typeOf(exampleById('sb-join')!.source)).toBe('Nat');
    expect(typeOf(exampleById('sb-bounded')!.source)).toBe('{a: Bool, b: Bool}');
    expect(typeOf(exampleById('sb-top')!.source)).toBe('{first: Top, second: Top}');
    const items = checkProgramSub(parseProgram(exampleById('sb-getset-bad')!.source, 'sub'));
    expect(items.map((it) => !!it.type)).toEqual([true, true, true, false]);
  });
});
