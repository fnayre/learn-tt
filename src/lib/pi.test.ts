import { describe, expect, it } from 'vitest';
import { DEP_EXAMPLES, depExampleById } from './examples';
import {
  type DDeriv, checkPi, checkPiSource, cornerByName, convertible, fold, itemError, normalize, parsePi, parsePiTerm, printD, printPiChain, runMain,
} from './pi';

const typeOf = (src: string) => {
  const r = checkPiSource(src);
  const bad = r.items.find((it) => !it.type);
  if (bad) return `error: ${itemError(bad)?.error}`;
  const it = r.items.at(-1)!;
  return printD(fold(it.type!, r.patterns));
};
const rules = (d: DDeriv | undefined, out: string[] = []): string[] => {
  if (!d) return out;
  out.push(d.rule);
  d.premises.forEach((p) => rules(p, out));
  return out;
};
const result = (id: string) => {
  const p = parsePi(depExampleById(id)!.source);
  const r = checkPi(p);
  const run = runMain(p, r)!;
  expect(run.done, id).toBe(true);
  return printD(run.final);
};

describe('chapter 16: λΠ', () => {
  it('parses and prints Π, Σ, binders and recursion', () => {
    const show = (s: string) => printD(parsePiTerm(s));
    expect(show('(n : Nat) -> Vec n -> Nat')).toBe('(n : Nat) → Vec n → Nat');
    expect(show('(x : Nat) -> Nat')).toBe('Nat → Nat');
    expect(show('(n : Nat) * Vec n')).toBe('(n : Nat) × Vec n');
    expect(show('forall x : A. exists y : A. R x y')).toBe('(x : A) → (y : A) × R x y');
    expect(show('(m n : Nat) -> P m n')).toBe('(m : Nat) → (n : Nat) → P m n');
    expect(show('(1, (2, unit))')).toBe('(1, 2, unit)');
    expect(show('((1, 2), unit)')).toBe('((1, 2), unit)');
    expect(show('\\x y. natrec x of 0 => y | succ k, r => succ r')).toBe('λx y. natrec x of 0 ⇒ y | succ k, r ⇒ succ r');
    expect(show('(f : Nat -> Nat) -> Nat')).toBe('(Nat → Nat) → Nat');
    expect(show('(x : Nat)')).toBe('(x : Nat)');
    expect(show('succ (succ 0)')).toBe('2');
    expect(printD(parsePiTerm('(n : Nat) -> Vec n'), { ascii: true })).toBe('(n : Nat) -> Vec n');
    const p = parsePi('let f (x : Nat) (v : Vec x) : Nat = x\nf');
    expect(printD(p.items[0].type!)).toBe('(x : Nat) → Vec x → Nat');
    expect(printD(p.items[0].term!)).toBe('λx v. x');
  });

  it('substitutes without capture, and computes', () => {
    const defs = new Map([['plus', parsePiTerm('\\m n. natrec m of 0 => n | succ k, r => succ r')]]);
    expect(printD(normalize(parsePiTerm('plus 2 3'), defs))).toBe('5');
    // the bound y of the λ is renamed so that it doesn't capture the free y
    expect(printD(normalize(parsePiTerm('(\\x. \\y. x) y'), new Map()))).toBe("λy'. y");
    expect(convertible(parsePiTerm('plus 0 n'), parsePiTerm('n'), defs)).toBe(true);
    expect(convertible(parsePiTerm('plus n 0'), parsePiTerm('n'), defs)).toBe(false);
  });

  it('type families, Π and conversion', () => {
    expect(typeOf('let Answer (b : Bool) : Type = if b then Nat else Bool\nAnswer')).toBe('Bool → Type');
    expect(typeOf('let Answer (b : Bool) : Type = if b then Nat else Bool\nlet x : Answer true = 42\nx')).toBe('Answer true');
    const r = checkPiSource(depExampleById('pi-answer')!.source);
    expect(r.items[1].derivation!.rule).toBe('T-Conv');
    expect(typeOf(depExampleById('pi-dependent')!.source)).toBe('Answer true');
    expect(rules(checkPiSource(depExampleById('pi-dependent')!.source).items[1].derivation)).toContain('T-IfDep');
    expect(typeOf(depExampleById('pi-answer-bad')!.source)).toBe('error: 42 has type Nat, but it should have type Answer false (which computes to Bool)');
  });

  it('vectors: head of an empty vector is a type error', () => {
    expect(typeOf(depExampleById('pi-vec')!.source)).toBe('Nat');
    expect(typeOf(depExampleById('pi-head-bad')!.source)).toBe('error: nil has type Vec 0 (which computes to Unit), but it should have type Vec 1 (which computes to Nat × Unit)');
    // fst v type checks because Vec (succ n) computes to a pair type
    const r = checkPiSource(depExampleById('pi-vec')!.source);
    const head = r.items.find((it) => it.name === 'head')!;
    expect(rules(head.derivation)).toEqual(['T-Abs', 'T-Abs', 'T-Fst', 'T-Conv', 'T-Var']);
    const conv = r.convs.find((c) => c.shape === 'a pair type')!;
    expect(printD(fold(conv.found, r.patterns))).toBe('Vec (succ n)');
    expect(printD(fold(conv.expected, r.patterns))).toBe('Nat × Vec n');
  });

  it('dependent recursion: the motive', () => {
    const r = checkPiSource(depExampleById('pi-replicate')!.source);
    expect(r.items.every((it) => it.type)).toBe(true);
    const rep = r.items.find((it) => it.name === 'replicate')!;
    expect(rules(rep.derivation)).toContain('T-NatInd');
    // the same recursion with a fixed result type is rejected
    expect(typeOf(`${depExampleById('pi-vec')!.source.split('\nlet nil')[0]}\nlet bad (x : Nat) : Nat -> Nat = \\n. natrec n of 0 => 0 | succ k, r => r\nlet rep (n : Nat) (x : Nat) : Vec n = natrec (succ n) of 0 => unit | succ k, r => (x, r)`))
      .toMatch(/^error: /);
  });

  it('the examples check as intended, and compute', () => {
    for (const e of DEP_EXAMPLES) {
      const r = checkPiSource(e.source, cornerByName(e.corner ?? 'λP'));
      const ok = r.items.every((it) => it.type);
      expect(ok, `${e.id}: ${r.items.map((it) => itemError(it)?.error).filter(Boolean).join('; ')}`).toBe(!e.id.endsWith('-bad'));
    }
    expect(result('pi-answer')).toBe('Bool');
    expect(result('pi-dependent')).toBe('42');
    expect(result('pi-vec')).toBe('2');
    expect(result('pi-replicate')).toBe('(8, 9, 0, 0, 0, unit)');
    expect(result('pi-printf')).toBe('6');
    expect(result('pi-sigma')).toBe('6');
  });

  it('proofs: computation, induction, and what needs induction', () => {
    const r = checkPiSource(depExampleById('pi-equality-bad')!.source);
    const err = (name: string) => itemError(r.items.find((it) => it.name === name)!)?.error;
    expect(err('wrong')).toBe('unit has type Unit, but it should have type Eq (plus 2 2) 5 (which computes to Empty)');
    expect(err('tooFast')).toBe('refl n has type Eq n n, but it should have type Eq (plus n 0) n');
    const good = checkPiSource(depExampleById('pi-equality')!.source);
    expect(rules(good.items.find((it) => it.name === 'plusZero')!.derivation)).toContain('T-NatInd');
  });

  it('λΠ: no Π over types', () => {
    expect(typeOf(depExampleById('pi-poly-bad')!.source)).toMatch(/^error: \(A : Type\) → A → A: polymorphism, a term that depends on a type needs the rule \(Kind, Type\), which λP doesn.t have/);
    expect(typeOf('postulate P : Nat -> Type\nlet f : (Q : Nat -> Type) -> Nat = \\Q. 0')).toMatch(/rule \(Kind, Type\), which λP/);
    expect(typeOf('let f (n : Nat) : Type = n')).toMatch(/^error: n has type Nat, but it should have type Type/);
    expect(typeOf('let x : 3 = 3')).toBe('error: 3 is not a type: it is a term of type Nat');
    expect(typeOf('\\x. x')).toMatch(/type of x is unknown/);
  });

  it('the solutions of the exercises check', () => {
    const vec = depExampleById('pi-vec')!.source.split('\nhead 1')[0];
    const rep = depExampleById('pi-replicate')!.source.split('\n-- The vector to recurse')[0];
    const eq = depExampleById('pi-equality')!.source;
    expect(typeOf(`${vec}\nlet second (n : Nat) (v : Vec (succ (succ n))) : Nat = fst (snd v)`)).toBe('(n : Nat) → Vec (succ (succ n)) → Nat');
    expect(typeOf(`${vec}\nlet map (f : Nat -> Nat) (n : Nat) : Vec n -> Vec n =\n  natrec n of 0 => \\v. unit | succ k, r => \\v. (f (fst v), r (snd v))`)).toBe('(Nat → Nat) → (n : Nat) → Vec n → Vec n');
    expect(typeOf(`${eq}\nlet plusSucc (m n : Nat) : Eq (plus m (succ n)) (succ (plus m n)) =\n  natrec m of 0 => refl n | succ k, r => r`)).toBe('(m : Nat) → (n : Nat) → Eq (plus m (succ n)) (succ (plus m n))');
    expect(typeOf(`${rep}\nlet append (m n : Nat) (xs : Vec m) (ys : Vec n) : Vec (plus m n) =\n  natrec m of 0 => ys | succ k, r => (fst xs, r)`)).toBe('error: xs is not a pair: its type is Vec m');
    expect(typeOf(`${rep}\nlet append (m n : Nat) (xs : Vec m) (ys : Vec n) : Vec (plus m n) =\n  (natrec m of 0 => \\xs. ys | succ k, r => \\xs. (fst xs, r (snd xs))\n    : Vec m -> Vec (plus m n)) xs`)).toBe('(m : Nat) → (n : Nat) → Vec m → Vec n → Vec (plus m n)');
    expect(typeOf('postulate Person : Type\npostulate Loves : Person -> Person -> Type\nlet c : (forall y : Person. exists x : Person. Loves x y) -> exists x : Person. forall y : Person. Loves x y = \\f. (fst (f y), \\y. snd (f y))')).toBe('error: y is not defined');
  });
});

describe('printPiChain', () => {
  it('splits a type at its top-level arrows, and joins back to printD', () => {
    for (const src of ['(A : Type) -> A -> A -> Type', '(A : Type) -> (P : A -> Type) -> (x : A) -> P x', 'Nat', '(Nat -> Nat) -> Nat', 'Type', 'Nat -> \\x. x']) {
      const t = parsePiTerm(src);
      expect(printPiChain(t).join(' → ')).toBe(printD(t));
    }
    expect(printPiChain(parsePiTerm('(A : Type) -> (P : A -> Type) -> (x : A) -> P x'))).toEqual(['(A : Type)', '(P : A → Type)', '(x : A)', 'P x']);
  });
});
