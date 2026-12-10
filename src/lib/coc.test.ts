import { describe, expect, it } from 'vitest';
import { DEP_EXAMPLES, depExampleById } from './examples';
import { CORNERS, LC, STAR, checkPi, checkPiSource, cornerByName, fold, itemError, parsePi, printD, runMain, type Corner, type DDeriv } from './pi';

const src = (id: string) => depExampleById(id)!.source;
const typeOf = (s: string, c: Corner = LC) => {
  const r = checkPiSource(s, c);
  const bad = r.items.find((it) => !it.type);
  if (bad) return `error: ${itemError(bad)?.error}`;
  return printD(fold(r.items.at(-1)!.type!, r.patterns));
};
const run = (s: string, c: Corner = LC) => {
  const p = parsePi(s);
  const r = checkPi(p, c);
  expect(r.items.every((it) => it.type), r.items.map((it) => itemError(it)?.error).filter(Boolean).join('; ')).toBe(true);
  const t = runMain(p, r)!;
  expect(t.done).toBe(true);
  return printD(t.final);
};
/** The corners that accept a type (as the type of a postulate). */
const cornersFor = (T: string) => CORNERS.filter((c) => !typeOf(`postulate x : ${T}`, c).startsWith('error')).map((c) => c.name).join(' ');
const sides = (d: DDeriv | undefined, out: string[] = []): string[] => {
  if (!d) return out;
  if (d.rule === 'T-Pi' && d.side) out.push(d.side);
  d.premises.forEach((p) => sides(p, out));
  return out;
};

describe('chapter 17: the λ-cube and the Calculus of Constructions', () => {
  it('has eight corners and λ*', () => {
    expect(CORNERS.map((c) => c.name).join(' ')).toBe('λ→ λ2 λω̲ λω λP λP2 λPω̲ λC');
    expect(cornerByName('λC')).toBe(LC);
    expect(cornerByName('λPω_')!.name).toBe('λPω̲');
    expect(cornerByName('λ*')).toBe(STAR);
  });

  it('each Π rule is one axis of the cube', () => {
    expect(cornersFor('Nat -> Nat')).toBe('λ→ λ2 λω̲ λω λP λP2 λPω̲ λC');
    expect(cornersFor('(A : Type) -> A')).toBe('λ2 λω λP2 λC');
    expect(cornersFor('Type -> Type')).toBe('λω̲ λω λPω̲ λC');
    expect(cornersFor('Nat -> Type')).toBe('λP λP2 λPω̲ λC');
    expect(cornersFor('(F : Type -> Type) -> F Nat -> F Nat')).toBe('λω λC');
    expect(cornersFor('(P : Nat -> Type) -> P 0 -> P 0')).toBe('λP2 λC');
    expect(cornersFor('(A : Type) -> A -> Type')).toBe('λPω̲ λC');
    // the derivation names the rule each Π uses
    const r = checkPiSource('postulate x : (A : Type) -> (P : A -> Type) -> (y : A) -> P y', LC);
    expect(sides(r.items[0].formation)).toEqual(['(Kind, Type)', '(Kind, Type)', '(Type, Kind)', '(Type, Type)']);
    const r2 = checkPiSource('postulate x : (A : Type) -> A -> A', LC);
    expect(sides(r2.items[0].formation)).toEqual(['(Kind, Type)', '(Type, Type)']);
  });

  it('says which rule is missing, for Π, λ and large elimination', () => {
    expect(typeOf('let id (A : Type) (x : A) : A = x', CORNERS[4])).toBe("error: (A : Type) → A → A: polymorphism, a term that depends on a type needs the rule (Kind, Type), which λP doesn't have (λ2, λω, λP2, λC do)");
    expect(typeOf('let F = \\A:Type. A', CORNERS[1])).toBe("error: λA:Type. A has type Type → Type: a type operator, a type that depends on a type needs the rule (Kind, Kind), which λ2 doesn't have (λω̲, λω, λPω̲, λC do)");
    expect(typeOf('let T : Type = if true then Nat else Bool', CORNERS[0])).toMatch(/^error: this if computes a type from a value: .* needs the rule \(Type, Kind\), which λ→ doesn't have/);
    expect(typeOf('let T : Type = if true then Nat else Bool', CORNERS[4])).toBe('Type');
    expect(typeOf('let P : Type = (A : Type) * A')).toMatch(/^error: Type is not a type of values \(its type is Kind\): a Σ pairs two values/);
  });

  it('the tour: each item needs its corner', () => {
    const p = parsePi(src('coc-tour'));
    const accepted = (c: Corner) => checkPi(p, c).items.map((it) => it.type ? 1 : 0).join('');
    expect(accepted(CORNERS[0])).toBe('1000000');
    expect(accepted(CORNERS[1])).toBe('1100000');
    expect(accepted(CORNERS[2])).toBe('1010000');
    expect(accepted(CORNERS[4])).toBe('1001000');
    expect(accepted(CORNERS[6])).toBe('1011100');
    expect(accepted(LC)).toBe('1111111');
    expect(run(src('coc-tour'))).toBe('(true, false, true, unit)');
  });

  it('impredicativity: Id is a Type, and id applies to it', () => {
    expect(typeOf(`${src('coc-poly').split('\ncompose')[0]}\nId`)).toBe('Type');
    expect(run(src('coc-poly'))).toBe('42');
    expect(run(src('coc-church'))).toBe('6');
    expect(run(src('coc-data'))).toBe('4');
  });

  it('higher-order logic and Leibniz equality', () => {
    const r = checkPiSource(src('coc-logic'), LC);
    expect(printD(fold(r.items.find((it) => it.name === 'notEx')!.type!, r.patterns))).toBe('(A : Type) → (P : A → Type) → Not (Ex A P) → (x : A) → Not (P x)');
    expect(typeOf(src('coc-leibniz'))).toBe('Eq Bool true false → False');
    expect(typeOf(src('coc-ind'))).toBe('(n : Nat) → Eq Nat (plus n 0) n');
  });

  it('the limits of λC, which Type : Type removes', () => {
    const r = checkPiSource(src('coc-limits-bad'), LC);
    const err = (name: string) => itemError(r.items.find((it) => it.name === name)!)?.error;
    expect(err('ind')).toMatch(/^z has type P czero .*, but it should have type P n$/);
    expect(err('IsTrue')).toBe('Type has type Kind, but it should have type Type');
    const star = checkPiSource(src('coc-limits-bad'), STAR);
    expect(star.items.find((it) => it.name === 'IsTrue')!.type).not.toBeNull();
    expect(star.items.find((it) => it.name === 'ind')!.type).toBeNull();
    expect(run(src('coc-star'), STAR)).toBe('Nat');
    expect(typeOf(src('coc-star'), LC)).toMatch(/^error: Type has type Kind, but it should have type Type/);
  });

  it('the examples check in their corner', () => {
    for (const e of DEP_EXAMPLES.filter((e) => e.id.startsWith('coc-'))) {
      const r = checkPiSource(e.source, cornerByName(e.corner!)!);
      expect(r.items.every((it) => it.type), e.id).toBe(!e.id.endsWith('-bad'));
    }
  });

  it('the solutions of the exercises check', () => {
    const church = src('coc-church').split('\nlet two')[0];
    expect(run(`${church}\nlet two : CNat = csucc (csucc czero)\nlet three : CNat = csucc two\nlet cexp (m n : CNat) : CNat = n CNat (csucc czero) (cmult m)\ntoNat (cexp two three)`)).toBe('8');
    const cong = 'let cong (A B : Type) (f : A -> B) (x y : A) (e : Eq A x y) : Eq B (f x) (f y) =\n  e (\\z. Eq B (f x) (f z)) (refl B (f x))';
    expect(typeOf(`${src('coc-ind')}\n${cong}\nlet plusZero2 : (n : Nat) -> Eq Nat (plus n 0) n =\n  ind (\\n. Eq Nat (plus n 0) n) (refl Nat 0) (\\k e. cong Nat Nat (\\m. succ m) (plus k 0) k e)`)).toBe('(n : Nat) → Eq Nat (plus n 0) n');
    const leib = src('coc-leibniz');
    expect(typeOf(`${leib}\nlet zeroNotOne (e : Eq Nat 0 1) : False =\n  e (\\n. natrec n of 0 => Unit | succ k, r => False) unit`)).toBe('Eq Nat 0 1 → False');
    const lg = src('coc-logic');
    const witness = 'let witness (A : Type) (P : A -> Type) (e : Ex A P) : A = e A (\\x px. x)';
    expect(typeOf(`${lg}\n${witness}`)).toBe('(A : Type) → (P : A → Type) → Ex A P → A');
    expect(typeOf(`${lg}\n${witness}\nlet proof (A : Type) (P : A -> Type) (e : Ex A P) : P (witness A P e) = e (P (witness A P e)) (\\x px. px)`)).toMatch(/^error: px has type P x, but it should have type P \(witness A P e\)/);
    expect(typeOf('let U : Type = (A : Type) * Unit\nlet El (u : U) : Type = fst u\nlet u : U = (U, unit)\nEl u', STAR)).toBe('Type');
  });
});
