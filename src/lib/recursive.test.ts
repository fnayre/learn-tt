import { describe, expect, it } from 'vitest';
import { run } from './eval';
import { EXAMPLES, exampleById } from './examples';
import { parseProgram, parseTerm, parseType } from './parser';
import { foldAliases, print, printType } from './print';
import { contractiveError, equiRec, equivalences, eraseFolds, unroll } from './recursive';
import { checkProgram, firstError } from './typecheck';

const ty = (s: string) => parseType(s, 'rec');
const check = (src: string, mode: 'iso' | 'equi' = 'iso') => {
  const p = parseProgram(src, 'rec');
  return checkProgram(p, undefined, { closedTypes: true, recursive: mode, aliases: p.types });
};
const typeOf = (src: string, mode: 'iso' | 'equi' = 'iso') => {
  const p = parseProgram(src, 'rec');
  const items = check(src, mode);
  const last = items[items.length - 1];
  return last.type ? printType(foldAliases(last.type, p.types ?? [])) : `error: ${firstError(last.derivation)?.error}`;
};
const runEx = (id: string) => {
  const p = parseProgram(exampleById(id)!.source, 'rec');
  return run(p.main!.term, 'cbv', new Map(p.defs.map((d) => [d.name, d.term])));
};

describe('chapter 14: recursive types', () => {
  it('parses and prints μ, fold and unfold', () => {
    expect(printType(ty('mu L. Unit + Nat * L'))).toBe('μL. Unit + Nat × L');
    expect(printType(ty('μX. X -> X'))).toBe('μX. X → X');
    expect(printType(ty('(mu X. X -> Nat) -> Nat'))).toBe('(μX. X → Nat) → Nat');
    expect(print(parseTerm('\\x:mu X. X -> X. (unfold x) x', 'rec'))).toBe('λx:μX. X → X. unfold x x');
    expect(print(parseTerm('fold (\\x:Nat. x) as mu H. Nat -> Nat', 'rec'))).toBe('fold (λx:Nat. x) as μH. Nat → Nat');
    expect(() => parseProgram('type L = Unit + Nat * L\nunit', 'rec')).toThrow(/mu/);
  });

  it('rejects types that are not contractive', () => {
    expect(contractiveError(ty('mu X. X'))).toMatch(/not contractive/);
    expect(contractiveError(ty('mu X. mu Y. X'))).toMatch(/not contractive/);
    expect(contractiveError(ty('mu X. Nat -> X'))).toBe(null);
    expect(contractiveError(ty('mu X. mu Y. X -> Y'))).toBe(null);
    expect(typeOf(exampleById('rc-loop-bad')!.source)).toMatch(/not contractive/);
  });

  it('decides equality of infinite trees, with cycles', () => {
    const eq = (a: string, b: string) => equiRec(ty(a), ty(b)).ok;
    expect(eq('mu H. Nat -> H', 'mu H. Nat -> Nat -> H')).toBe(true);
    expect(eq('mu H. Nat -> H', 'Nat -> mu H. Nat -> H')).toBe(true);
    expect(eq('mu X. Nat -> X', 'mu X. Bool -> X')).toBe(false);
    expect(eq('mu L. Unit + Nat * L', 'Unit + Nat * (Unit + Nat * (mu L. Unit + Nat * L))')).toBe(true);
    expect(eq('mu L. Unit + Nat * L', 'mu L. Unit + Bool * L')).toBe(false);
    expect(eq('mu A. Nat -> mu B. Bool -> A', 'Nat -> mu C. Bool -> Nat -> C')).toBe(true);
    // the chapter's exercises
    expect(eq('mu X. Nat * X', 'Nat * (mu Y. Nat * Nat * Y)')).toBe(true);
    expect(eq('mu X. Nat -> X', 'Nat -> mu Y. Nat -> Y')).toBe(true);
    // the derivation closes a cycle
    const d = equiRec(ty('mu H. Nat -> H'), ty('mu H. Nat -> Nat -> H'));
    const rules: string[] = [];
    const walk = (d: ReturnType<typeof equiRec>): void => { rules.push(d.rule); d.premises.forEach(walk); };
    walk(d);
    expect(rules).toContain('Q-Assume');
    expect(rules[0]).toBe('Q-MuL');
  });

  it('unrolls a type into its infinite tree', () => {
    expect(printType(unroll(ty('mu H. Nat -> H'), 3))).toBe('Nat → Nat → Nat → …');
    expect(printType(unroll(ty('mu L. Unit + Nat * L'), 4))).toBe('Unit + Nat × (Unit + Nat × …)');
  });

  it('iso-recursive: fold and unfold convert, and nothing else does', () => {
    const NL = 'type NatList = mu L. Unit + Nat * L\n';
    expect(typeOf(NL + 'fold (inl unit as Unit + Nat * NatList) as NatList')).toBe('NatList');
    expect(typeOf(NL + '\\l:NatList. unfold l')).toBe('NatList → Unit + Nat × NatList');
    expect(typeOf(NL + 'inl unit as NatList')).toMatch(/write fold \(inl … as Unit \+ Nat × NatList\) as NatList/);
    expect(typeOf(NL + '\\l:NatList. case l of inl u => 0 | inr p => fst p')).toMatch(/case unfold t of/);
    expect(typeOf('unfold 0')).toMatch(/recursive type/);
    expect(typeOf('fold 0 as Nat')).toMatch(/needs a recursive type/);
    expect(typeOf('\\x:X. x')).toMatch(/not bound/);
  });

  it('equi-recursive: a μ type is its unfolding, and the checker proves it', () => {
    const NL = 'type NatList = mu L. Unit + Nat * L\n';
    expect(typeOf(NL + 'inl unit as NatList', 'equi')).toBe('NatList');
    expect(typeOf(NL + '\\l:NatList. case l of inl u => 0 | inr p => fst p', 'equi')).toBe('NatList → Nat');
    expect(typeOf('(\\x:mu X. X -> X. x x) (\\x:mu X. X -> X. x x)', 'equi')).toBe('μX. X → X');
    const items = check(exampleById('rc-hungry-equi')!.source, 'equi');
    const eqs = items.flatMap((it) => equivalences(it.derivation));
    expect(eqs.length).toBeGreaterThan(0);
    expect(eqs.every((e) => e.d.ok)).toBe(true);
  });

  it('every example type-checks as intended, and the iso examples need no change for equi', () => {
    for (const e of EXAMPLES.filter((e) => e.level === 'rec')) {
      const ok = (mode: 'iso' | 'equi') => check(e.source, mode).every((it) => it.type);
      if (e.id.endsWith('-bad')) { expect(ok('iso'), e.id).toBe(false); expect(ok('equi'), e.id).toBe(false); }
      else if (e.id.endsWith('-equi')) { expect(ok('iso'), e.id).toBe(false); expect(ok('equi'), e.id).toBe(true); }
      else { expect(ok('iso'), e.id).toBe(true); expect(ok('equi'), e.id).toBe(true); }
    }
  });

  it('erasing fold and unfold gives a well-typed equi-recursive program with the same result', () => {
    for (const id of ['rc-list', 'rc-tree', 'rc-stream', 'rc-counter', 'rc-fix']) {
      const p = parseProgram(exampleById(id)!.source, 'rec');
      const q = { ...p, defs: p.defs.map((d) => ({ ...d, term: eraseFolds(d.term) })), main: { ...p.main!, term: eraseFolds(p.main!.term) } };
      expect(checkProgram(q, undefined, { closedTypes: true, recursive: 'equi' }).every((it) => it.type), id).toBe(true);
      const r = run(q.main.term, 'cbv', new Map(q.defs.map((d) => [d.name, d.term])));
      expect(print(r.final), id).toBe(print(runEx(id).final));
    }
  });

  it('runs the examples', () => {
    expect(print(runEx('rc-list').final)).toBe('6');
    expect(print(runEx('rc-tree').final)).toBe('6');
    expect(print(runEx('rc-stream').final)).toBe('8');
    expect(print(runEx('rc-counter').final)).toBe('3');
    expect(print(runEx('rc-list-equi').final)).toBe('3');
    expect(print(runEx('rc-fix').final)).toBe('10');
    expect(runEx('rc-omega').outcome).toBe('diverged');
    expect(runEx('rc-list').steps.some((s) => s.rules.includes('E-UnfoldFold'))).toBe(true);
    const r = run(parseTerm('unfold 0', 'rec'), 'cbv');
    expect(r.outcome).toBe('stuck');
  });
});
