import { describe, expect, it } from 'vitest';
import { DEP_EXAMPLES, depExampleById } from './examples';
import { LC, checkPiSource, cornerByName, itemError, parsePi, printD, runMain } from './pi';

const src = (id: string) => depExampleById(id)!.source;
const check = (s: string) => checkPiSource(s, LC);
const item = (s: string, name: string | null) => check(s).items.find((it) => it.name === name)!;
const typeOf = (s: string, name: string) => {
  const it = item(s, name);
  return it.type ? printD(it.type) : `error: ${itemError(it)?.error}`;
};
const run = (s: string) => {
  const r = runMain(parsePi(s), check(s));
  return r && r.done ? { final: printD(r.final), rules: r.steps.map((x) => x.unfolded ? 'δ' : x.rule) } : null;
};

describe('chapter 21: equality', () => {
  it('checks every example of the chapter, and rejects the bad ones', () => {
    const ex = DEP_EXAMPLES.filter((e) => e.id.startsWith('eq-'));
    expect(ex.length).toBe(11);
    for (const e of ex) {
      const r = checkPiSource(e.source, cornerByName(e.corner!));
      const bad = r.items.filter((it) => !it.type).map((it) => it.name);
      if (e.id === 'eq-refl-bad') expect(bad).toEqual(['plusZero', 'twoTwoFive']);
      else if (e.id === 'eq-k-bad') expect(bad).toEqual(['K']);
      else if (e.id === 'eq-cong-bad') expect(bad).toEqual(['cong']);
      else expect(bad, e.id).toEqual([]);
    }
  });

  it('declares the identity type, whose eliminator is J', () => {
    const eq = item(src('eq-refl'), 'Eq');
    expect(printD(eq.type!)).toBe('(A : Type) → A → A → Type');
    expect(eq.cons!.map((c) => `${c.name} : ${printD(c.type!)}`)).toEqual(['refl : (A : Type) → (x : A) → Eq A x x']);
    expect(printD(eq.elim!.type)).toBe('(A : Type) → (x : A) → (P : (y : A) → Eq A x y → Type) → P x (refl A x) → (y : A) → (e : Eq A x y) → P y e');
  });

  it('refl proves what computes, and nothing else', () => {
    expect(typeOf(src('eq-refl'), 'twoTwo')).toBe('Eq Nat (plus 2 2) 4');
    expect(typeOf(src('eq-refl'), 'zeroPlus')).toBe('(n : Nat) → Eq Nat (plus 0 n) n');
    expect(typeOf(src('eq-refl-bad'), 'plusZero')).toBe('error: refl Nat n has type Eq Nat n n, but it should have type Eq Nat (plus n 0) n');
    expect(typeOf(src('eq-refl-bad'), 'twoTwoFive')).toContain('which computes to Eq Nat 4 5');
    // Eq is for values: Type is not a Type
    expect(typeOf(`${src('eq-refl')}\nlet natNat : Eq Type Nat Nat = refl Type Nat`, 'natNat')).toMatch(/^error/);
  });

  it('cong, step by step: motive, base case, J', () => {
    const s = src('eq-cong-steps');
    expect(typeOf(s, 'base')).toBe('P x (refl A x)');
    expect(typeOf(s, 'cong')).toBe('(y : A) → (e : Eq A x y) → P y e');
    expect(run(s)!.final).toBe('refl B (f x)');
    expect(run(s)!.rules).toContain('ι');
    expect(typeOf(src('eq-cong-bad'), 'cong')).toBe('error: refl B (f y) has type Eq B (f y) (f y), but it should have type P x (refl A x) (which computes to Eq B (f x) (f x))');
  });

  it('J computes on refl, and transport rewrites types with proofs', () => {
    const j = run(src('eq-j'))!;
    expect(j.final).toBe('refl Nat 4');
    expect(j.rules).toContain('ι');
    expect(typeOf(src('eq-use'), 'use')).toBe('(n : Nat) → P (plus n 0) → P n');
    expect(typeOf(src('eq-use'), 'appendNil')).toBe('(A : Type) → (n : Nat) → Vec A n → Vec A n');
    expect(run(src('eq-use'))!.final).toBe('vcons Nat 1 7 (vcons Nat 0 8 (vnil Nat))');
    // without the proof, the vector's length is plus n 0
    const bad = `${src('eq-use').split('\nappendNil Nat')[0]}\nlet appendNilBad (A : Type) (n : Nat) (xs : Vec A n) : Vec A n = append A n 0 xs (vnil A)`;
    expect(typeOf(bad, 'appendNilBad')).toBe('error: append A n 0 xs (vnil A) has type Vec A (plus n 0), but it should have type Vec A n');
  });

  it('proves no confusion, Leibniz equivalence, and facts about proofs, but not K', () => {
    expect(typeOf(src('eq-constructors'), 'yesNotNo')).toBe('Eq B yes no → Empty');
    expect(typeOf(src('eq-constructors'), 'succInj')).toBe('(m : Nat) → (n : Nat) → Eq Nat (succ m) (succ n) → Eq Nat m n');
    expect(typeOf(src('eq-leibniz'), 'fromLeibniz')).toBe('(A : Type) → (x : A) → (y : A) → Leibniz A x y → Eq A x y');
    expect(typeOf(src('eq-proofs'), 'symSym')).toBe('(A : Type) → (x : A) → (y : A) → (e : Eq A x y) → Eq (Eq A x y) (sym A y x (sym A x y e)) e');
    expect(typeOf(src('eq-k-bad'), 'K')).toBe('error: q has type Eq A x y, but it should have type Eq A x x');
  });

  it('an axiom blocks computation', () => {
    const r = run(src('eq-funext'))!;
    expect(r.final.startsWith('elimEq (Nat → Nat)')).toBe(true);
    expect(r.final).toContain('funext Nat Nat');
  });

  it('checks the solutions to the exercises', () => {
    const use = src('eq-use').split('\npostulate P')[0];
    const ex1 = `${src('eq-proofs')}
let transReflRight (A : Type) (x y : A) (e : Eq A x y) : Eq (Eq A x y) (trans A x y y e (refl A y)) e =
  refl (Eq A x y) e`;
    expect(typeOf(ex1, 'transReflRight')).not.toMatch(/^error/);
    const ex2 = `${use}
let sym (A : Type) (x y : A) (e : Eq A x y) : Eq A y x =
  elimEq A x (\\y e. Eq A y x) (refl A x) y e
let trans (A : Type) (x y z : A) (p : Eq A x y) (q : Eq A y z) : Eq A x z =
  elimEq A y (\\z q. Eq A x z) p z q
let plusSucc (m n : Nat) : Eq Nat (plus m (succ n)) (succ (plus m n)) =
  ind (\\m. Eq Nat (plus m (succ n)) (succ (plus m n))) (refl Nat (succ n))
    (\\k r. cong Nat Nat (\\x. succ x) (plus k (succ n)) (succ (plus k n)) r) m
let plusComm (m n : Nat) : Eq Nat (plus m n) (plus n m) =
  ind (\\m. Eq Nat (plus m n) (plus n m)) (sym Nat (plus n 0) n (plusZero n))
    (\\k r. trans Nat (succ (plus k n)) (succ (plus n k)) (plus n (succ k))
       (cong Nat Nat (\\x. succ x) (plus k n) (plus n k) r)
       (sym Nat (plus n (succ k)) (succ (plus n k)) (plusSucc n k))) m`;
    expect(typeOf(ex2, 'plusComm')).toBe('(m : Nat) → (n : Nat) → Eq Nat (plus m n) (plus n m)');
    const ex3 = `${src('eq-leibniz').split('\n-- Chapter 17')[0]}
let cong (A B : Type) (f : A -> B) (x y : A) (e : Eq A x y) : Eq B (f x) (f y) =
  transport A (\\z. Eq B (f x) (f z)) x y e (refl B (f x))
let sym (A : Type) (x y : A) (e : Eq A x y) : Eq A y x =
  transport A (\\z. Eq A z x) x y e (refl A x)`;
    expect(check(ex3).items.every((it) => it.type)).toBe(true);
    const ex4 = `${src('eq-constructors')}\nlet oneNotThree (e : Eq Nat 1 3) : Empty = zeroNotSucc 1 (succInj 0 2 e)`;
    expect(typeOf(ex4, 'oneNotThree')).toBe('Eq Nat 1 3 → Empty');
    const ex5 = `${src('eq-refl')}
let a (n : Nat) : Eq Nat (plus 1 n) (succ n) = refl Nat (succ n)
let b (n : Nat) : Eq Nat (plus n 1) (succ n) = refl Nat (succ n)
let c : Eq (Nat -> Nat) (\\n. plus 0 n) (\\n. n) = refl (Nat -> Nat) (\\n. n)
let d : Eq (Nat -> Nat) (\\n. plus n 0) (\\n. n) = refl (Nat -> Nat) (\\n. n)`;
    expect(check(ex5).items.filter((it) => !it.type).map((it) => it.name)).toEqual(['b', 'd']);
  });
});
