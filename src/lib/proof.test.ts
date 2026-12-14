import { describe, expect, it } from 'vitest';
import { DEP_EXAMPLES, depExampleById } from './examples';
import {
  type DProgram, type Goal, CCW, LC, checkPi, checkPiSource, cornerByName, defsOf, fold, itemError, normalize, parsePi, parsePiTerm,
  printD, runMain, whnf,
} from './pi';

const src = (id: string) => depExampleById(id)!.source;
const cornerOf = (id: string) => cornerByName(depExampleById(id)!.corner!)!;
const check = (s: string, corner = LC) => checkPiSource(s, corner);
const item = (s: string, name: string | null, corner = LC) => check(s, corner).items.find((it) => it.name === name)!;
const typeOf = (s: string, name: string, corner = LC) => {
  const it = item(s, name, corner);
  return it.type ? printD(it.type, { implicits: false }) : `error: ${itemError(it)?.error}`;
};
const elab = (s: string, name: string, corner = LC) => printD(item(s, name, corner).elab!);
const run = (s: string, corner = LC) => {
  const r = runMain(parsePi(s), check(s, corner));
  return r && r.done ? printD(r.final) : null;
};
/** A goal's type as the Goals tab shows it: computed, with the definitions folded back. */
const goalShown = (s: string, g: Goal) => {
  const res = check(s);
  const defs = defsOf(g.ctx);
  return printD(fold(normalize(whnf(g.type, defs), defs), res.patterns), { implicits: false });
};
const goals = (s: string, name: string) => item(s, name).goals!.map((g) => `${g.name} : ${goalShown(s, g)}`);

describe('chapter 22: a tiny proof assistant', () => {
  it('checks every example of the chapter, and rejects the bad ones', () => {
    const ex = DEP_EXAMPLES.filter((e) => e.id.startsWith('pa-'));
    expect(ex.length).toBe(14);
    for (const e of ex) {
      const r = checkPiSource(e.source, cornerByName(e.corner!));
      const bad = r.items.filter((it) => !it.type).map((it) => it.name);
      if (e.id === 'pa-holes-bad') expect(bad).toEqual(['twoTwoFive', 'mystery']);
      else if (e.id === 'pa-motive-bad') expect(bad).toEqual(['flip', 'one']);
      else if (e.id === 'pa-universes-bad') expect(bad).toEqual(['U', 'Box']);
      else expect(bad, e.id).toEqual([]);
    }
  });

  it('proves plusZero by refining goals', () => {
    expect(goals(src('pa-goal-1'), 'plusZero')).toEqual(['?1 : Eq Nat (plus n 0) n']);
    expect(goals(src('pa-goal-2'), 'plusZero')).toEqual([
      '?zero : Eq Nat 0 0',
      '?succ : (k : Nat) → Eq Nat (plus k 0) k → Eq Nat (succ (plus k 0)) (succ k)',
    ]);
    const s3 = src('pa-goal-3');
    expect(goals(s3, 'plusZero')).toEqual(['?step : Eq Nat (succ (plus k 0)) (succ k)']);
    const g = item(s3, 'plusZero').goals![0];
    expect(g.ctx.filter((e) => e.kind === 'var').map((e) => `${e.name} : ${goalShown(s3, { ...g, type: e.type })}`)).toEqual(['n : Nat', 'k : Nat', 'r : Eq Nat (plus k 0) k']);
    // an incomplete definition has its type, but no value
    const it = item(s3, 'plusZero');
    expect(printD(it.type!)).toBe('(n : Nat) → Eq Nat (plus n 0) n');
    expect(check(s3).ctx.find((e) => e.name === 'plusZero')!.kind).toBe('postulate');
    // step 4: ?x and ?y are determined by the goal, so unification fills them in; only ?e stays open
    const s4 = src('pa-goal-4');
    expect(goals(s4, 'plusZero')).toEqual(['?e : Eq Nat (plus k 0) k']);
    // as the Goals tab shows them, with the definitions folded back (unification computed plus k 0 to a natrec)
    const pats = check(s4).patterns;
    expect(item(s4, 'plusZero').solvedGoals!.map((g) => `${g.name} := ${printD(fold(g.solution, pats))} : ${printD(g.type)}`)).toEqual(['?x := plus k 0 : Nat', '?y := k : Nat']);
    expect(item(src('pa-goal-5'), 'plusZero').goals).toBeUndefined();
    expect(item(src('pa-goal-5'), 'plusZero').solvedGoals).toBeUndefined();
    expect(run(src('pa-goal-5'))).toBe('refl Nat 2');
    // the same with the user's own names: every goal that unification solves is reported as solved
    const mine = s4.replace('?x ?y ?e', '?a ?b ?c');
    expect(goals(mine, 'plusZero')).toEqual(['?c : Eq Nat (plus k 0) k']);
    expect(item(mine, 'plusZero').solvedGoals!.map((g) => g.name)).toEqual(['?a', '?b']);
    // a hole with nothing to say what it is for
    expect(typeOf(`let x = ?`, 'x')).toMatch(/couldn't find the type of \?/);
  });

  it('records the mode of each judgment', () => {
    const d = item(src('pa-goal-2'), 'plusZero').derivation!;
    expect(d.mode).toBe('check');
    expect(d.rule).toBe('T-Abs');
    const body = d.premises[0];
    expect([body.rule, body.mode]).toEqual(['T-Conv', 'check']);
    expect(body.premises[0].mode).toBe('synth');
  });

  it('solves unknowns by unification', () => {
    const s = src('pa-holes');
    expect(elab(s, 'twoTwo')).toBe('refl Nat (plus 2 2)');
    expect(item(s, 'twoTwo').metas!.map((m) => `${m.name} := ${printD(m.solution!)} by ${printD(m.solvedBy!.left)} ≡ ${printD(m.solvedBy!.right)} in ${printD(m.solvedIn!.left)} ≡ ${printD(m.solvedIn!.right)}`)).toEqual([
      '?1 := Nat by ?1 ≡ Nat in Eq ?1 ?2 ?2 ≡ Eq Nat (plus 2 2) 4',
      '?2 := plus 2 2 by ?2 ≡ plus 2 2 in Eq ?1 ?2 ?2 ≡ Eq Nat (plus 2 2) 4',
    ]);
    expect(typeOf(s, 'three')).toBe('Eq Nat 3 3');
    const bad = src('pa-holes-bad');
    expect(typeOf(bad, 'twoTwoFive')).toContain('which computes to Eq Nat 4 5');
    expect(typeOf(bad, 'mystery')).toMatch(/couldn't find a _, the argument A of refl/);
  });

  it('inserts implicit arguments, and solves them in order', () => {
    const s = src('pa-implicit');
    expect(typeOf(s, 'cong')).toBe('{A : Type} → {B : Type} → {x : A} → {y : A} → (f : A → B) → Eq A x y → Eq B (f x) (f y)');
    expect(elab(s, 'plusZero')).toBe('λn. ind (λx. Eq Nat (plus x 0) x) (refl Nat 0) (λk r. cong {Nat} {Nat} {plus k 0} {k} (λm. succ m) r) n');
    const ms = [...item(s, 'plusZero').metas!].sort((a, b) => a.order! - b.order!);
    expect(ms.map((m) => `${m.label}: ${printD(m.solution!)}`)).toEqual([
      'the implicit argument A of cong: Nat', 'the implicit argument B of cong: Nat',
      'the implicit argument x of cong: plus k 0', 'the implicit argument y of cong: k',
    ]);
    expect(elab(s, 'congSucc')).toBe('λm n e. cong {Nat} {Nat} {m} {n} (λx. succ x) e');
    expect(run(s)).toBe('refl Nat 2');
    // an implicit argument where there is none
    expect(typeOf(`${s.replace(/plusZero 2\n$/, '')}\nlet bad = plusZero {3}`, 'bad')).toMatch(/takes no implicit argument/);
  });

  it('finds J’s motive by pattern unification, and postpones the base case', () => {
    const s = src('pa-motive');
    expect(elab(s, 'cong')).toBe('λ{A}. λ{B}. λ{x}. λ{y}. λf e. elimEq A x (λy e. Eq B (f x) (f y)) (refl B (f x)) y e');
    expect(elab(s, 'sym')).toBe('λ{A}. λ{x}. λ{y}. λe. elimEq A x (λy e. Eq A y x) (refl A x) y e');
    expect(elab(s, 'trans')).toBe('λ{A}. λ{x}. λ{y}. λ{z}. λp q. elimEq A y (λz q. Eq A x z) p z q');
    expect(elab(s, 'transport')).toBe('λ{A}. λ{x}. λ{y}. λP e p. elimEq A x (λy e. P y) p y e');
    const ms = [...item(s, 'cong').metas!].sort((a, b) => a.order! - b.order!);
    expect(ms.map((m) => `${m.label}: ${printD(m.solution!)}`)).toEqual([
      'a _, the argument A of elimEq: A', 'a _, the argument x of elimEq: x', 'a _, the argument y of elimEq: y',
      'a _, the argument P of elimEq: λy e. Eq B (f x) (f y)', 'a _, the argument A of refl: B', 'a _, the argument x of refl: f x',
    ]);
    expect(printD(ms[3].solvedBy!.left)).toMatch(/^\?\d+ y e$/);
    // the base case's equation was put aside, and solved later
    const r = check(s);
    expect(r.convs.some((c) => c.unify === 'ok' && printD(c.term) === 'refl _ _')).toBe(true);
    expect(run(s)).toBe('refl Nat 4');
    // the motive type is shown without capturing trans's y
    const t = [...item(s, 'trans').metas!].find((m) => m.label.includes('argument P'))!;
    expect(printD(t.type)).toBe("(y' : A) → Eq A y y' → Type");
  });

  it('rewrites with less to write', () => {
    const s = src('pa-motive-use');
    expect(elab(s, 'use')).toBe('λn x. transport {Nat} {plus n 0} {n} P (plusZero n) x');
    expect(typeOf(s, 'appendNil')).toBe('{A : Type} → {n : Nat} → Vec A n → Vec A n');
    expect(run(s)).toBe('vcons Nat 1 7 (vcons Nat 0 8 (vnil Nat))');
  });

  it('abstracts every occurrence, and gives up on what is not a pattern', () => {
    const s = src('pa-motive-bad');
    expect(typeOf(s, 'flip')).toBe('error: refl _ _ has type Eq Nat (plus n 0) (plus n 0), but it should have type Eq Nat (plus n 0) (plus (plus n 0) 0)');
    const m = item(s, 'flip').metas!.find((x) => x.label.includes('argument P'))!;
    expect(printD(m.solution!)).toBe('λn e. Eq Nat n (plus n 0)');
    expect(typeOf(s, 'one')).toMatch(/^error: the checker couldn't solve \?\d+ 1 e ≡ Eq Nat 1 1: .* more than one way/);
  });

  it('universes: a cumulative tower, and an equation between types', () => {
    const s = src('pa-universes');
    for (const [n, T] of [['T0', 'Type1'], ['T1', 'Type2'], ['N', 'Type1'], ['natNat', 'Eq Type Nat Nat'], ['twoTwo', 'Eq Nat 2 2'], ['coe', '(A : Type) → (B : Type) → Eq Type A B → A → B']])
      expect(typeOf(s, n, CCW)).toBe(T);
    expect(printD(item(s, 'Eq', CCW).elim!.type)).toBe('(A : Type1) → (x : A) → (P : (y : A) → Eq A x y → Type2) → P x (refl A x) → (y : A) → (e : Eq A x y) → P y e');
    const n = item(s, 'N', CCW).derivation!;
    expect([n.rule, n.side]).toEqual(['T-Conv', 'Type ≤ Type1']);
    expect(run(s, CCW)).toBe('3');
    const bad = src('pa-universes-bad');
    expect(typeOf(bad, 'U', CCW)).toBe('error: Type has type Type1, but it should have type Type');
    expect(typeOf(bad, 'Box', CCW)).toMatch(/can only store values of types in Type/);
    // universes are CCω's only
    expect(typeOf('let T : Type = Type1', 'T')).toMatch(/universe of CCω/);
    // the programs of chapters 17 to 21 mean the same in CCω
    for (const e of DEP_EXAMPLES.filter((x) => x.corner === 'λC' && !x.id.startsWith('pa-'))) {
      const a = checkPiSource(e.source, LC).items.map((it) => !!it.type), b = checkPiSource(e.source, CCW).items.map((it) => !!it.type);
      expect(b, e.id).toEqual(a);
    }
  });

  it('proves theorems about lists', () => {
    const s = src('pa-lists');
    expect(typeOf(s, 'appendAssoc')).toBe('{A : Type} → (xs : List A) → (ys : List A) → (zs : List A) → Eq (List A) (append (append xs ys) zs) (append xs (append ys zs))');
    expect(goals(s, 'lengthAppend')).toEqual([
      '?nil : Eq Nat (length ys) (length ys)',
      "?cons : A → (xs' : List A) → Eq Nat (length (append xs' ys)) (plus (length xs') (length ys)) → Eq Nat (succ (length (append xs' ys))) (succ (plus (length xs') (length ys)))",
    ]);
    expect(run(s)).toBe('2');
  });

  it('elaborates to programs that the checker accepts as they are', () => {
    for (const e of DEP_EXAMPLES.filter((x) => x.id.startsWith('pa-') && !x.id.endsWith('-bad'))) {
      const corner = cornerOf(e.id);
      const prog = parsePi(e.source);
      const r = checkPi(prog, corner);
      const explicit: DProgram = {
        items: prog.items.map((it, i) => it.kind === 'def' || it.kind === 'main'
          ? { ...it, term: r.items[i].elab ?? it.term, type: it.type && r.items[i].type }
          : it),
      };
      const r2 = checkPi(explicit, corner);
      for (const [i, it] of r2.items.entries()) {
        expect(!!it.type, `${e.id} ${it.name}`).toBe(!!r.items[i].type);
        // nothing left to find, except the goals
        expect((it.metas ?? []).every((m) => m.kind === 'goal'), `${e.id} ${it.name}`).toBe(true);
      }
      // and the elaborated terms print and parse back
      for (const it of r.items) if (it.elab) expect(printD(parsePiTerm(printD(it.elab))), `${e.id} ${it.name}`).toBe(printD(it.elab));
    }
  });

  it('solves the exercises', () => {
    const lists = src('pa-lists').replace(/elimList _ _ \?nil \?cons xs/, 'elimList _ _ (refl _ _) (\\x xs r. cong (\\n. succ n) r) xs');
    expect(typeOf(lists, 'lengthAppend')).toBe('{A : Type} → (xs : List A) → (ys : List A) → Eq Nat (length (append xs ys)) (plus (length xs) (length ys))');
    expect(item(lists, 'lengthAppend').goals).toBeUndefined();
    // 2: the unknowns of use
    const u = [...item(src('pa-motive-use'), 'use').metas!].sort((a, b) => a.order! - b.order!);
    expect(u.map((m) => `${m.name} := ${printD(m.solution!)}`)).toEqual(['?1 := Nat', '?2 := plus n 0', '?3 := n'].map((x, i) => x.replace(/\?\d/, u[i].name)));
    // P comes first: P : Nat → Type against ?1 → Type; then plusZero n against Eq ?1 ?2 ?3
    expect(u.map((m) => m.solvedIn ? `${printD(m.solvedIn.left)} ≡ ${printD(m.solvedIn.right)}` : '')).toEqual([
      `Nat → Type ≡ ${u[0].name} → Type`, `Eq Nat (plus n 0) n ≡ Eq Nat ${u[1].name} ${u[2].name}`, `Eq Nat (plus n 0) n ≡ Eq Nat ${u[1].name} ${u[2].name}`,
    ]);
    // 3: flip, with its motive
    const flip = src('pa-motive-bad').replace('elimEq _ _ _ (refl _ _) _ e\n\n--', 'elimEq _ _ (\\y e. Eq Nat y (plus n 0)) (refl _ _) _ e\n\n--');
    expect(typeOf(flip, 'flip')).toBe('(n : Nat) → Eq Nat (plus n 0) n → Eq Nat n (plus n 0)');
    // 4: which unknowns can be found
    const h = `${src('pa-holes')}
let a (n : Nat) : Eq Nat (plus 1 n) (succ n) = refl _ _
let b (f : Nat -> Nat) : Eq Nat (f 2) (f 2) = refl _ _
let c (f : Nat -> Nat) (e : Eq Nat (f 2) 3) : Eq Nat (f 2) 3 = e
let d = refl Nat _`;
    expect(['a', 'b', 'c', 'd'].map((n) => !!item(h, n).type)).toEqual([true, true, true, false]);
    // 5: universes
    const us = `${src('pa-universes').replace(/coe Nat Nat natNat 3\n$/, '')}
let u1 : Type1 = Nat -> Type
let u2 : Type = (A : Type) -> A
let u3 : Type1 = Type -> Type
let u4 : Type2 = (A : Type1) -> A
let u5 : Type = Type1 -> Nat
let v1 : Type = Nat -> Type
let v3 : Type = Type -> Type
let v4 : Type1 = (A : Type1) -> A`;
    expect(['u1', 'u2', 'u3', 'u4', 'u5', 'v1', 'v3', 'v4'].map((n) => !!item(us, n, CCW).type)).toEqual([true, true, true, true, true, false, false, false]);
  });
});
