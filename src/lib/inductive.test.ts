import { describe, expect, it } from 'vitest';
import { DEP_EXAMPLES, depExampleById } from './examples';
import { type DItem, LC, LF, NormalizeError, checkPiSource, cornerByName, defsOf, itemError, parsePi, printD, runMain } from './pi';
import { Evaluator, convert, nbeNormalize, printValue } from './nbe';

const src = (id: string) => depExampleById(id)!.source;
const check = (s: string, corner = LC) => checkPiSource(s, corner);
const item = (s: string, name: string | null, corner = LC) => check(s, corner).items.find((it) => it.name === name)!;
const typeOf = (s: string, name: string | null = null, corner = LC) => {
  const it = name === null ? check(s, corner).items.at(-1)! : item(s, name, corner);
  return it.type ? printD(it.type) : `error: ${itemError(it)?.error}`;
};
const elimOf = (s: string, name: string) => printD(item(s, name).elim!.type);
const result = (id: string) => {
  const s = src(id);
  const r = runMain(parsePi(s), check(s));
  return r && r.done ? printD(r.final) : null;
};
const N = src('ind-nat').split('\n-- elimN')[0];
const errorsOf = (it: DItem) => [itemError(it)?.error, ...(it.cons ?? []).map((c) => c.type ? null : 'con')].filter(Boolean);

describe('chapter 20: inductive types', () => {
  it('checks every example of the chapter, and rejects the bad ones', () => {
    const ex = DEP_EXAMPLES.filter((e) => e.id.startsWith('ind-'));
    expect(ex.length).toBe(10);
    for (const e of ex) {
      const r = checkPiSource(e.source, cornerByName(e.corner!));
      const bad = r.items.filter((it) => !it.type).map((it) => it.name);
      if (e.id === 'ind-positivity-bad') expect(bad).toEqual(['Tm', 'T']);
      else if (e.id === 'ind-induction-bad') expect(bad).toEqual(['tooFast']);
      else if (e.id === 'ind-box-bad') expect(bad).toEqual(['Box']);
      else expect(bad, e.id).toEqual([]);
    }
  });

  it('declares a type, its constructors, and its eliminator, whose type is the induction principle', () => {
    const n = item(N, 'N');
    expect(printD(n.type!)).toBe('Type');
    expect(n.cons!.map((c) => `${c.name} : ${printD(c.type!)}`)).toEqual(['zero : N', 'suc : N → N']);
    expect(elimOf(N, 'N')).toBe('(P : N → Type) → P zero → ((n : N) → P n → P (suc n)) → (x : N) → P x');
    expect(elimOf(src('ind-list'), 'List')).toBe('(A : Type) → (P : List A → Type) → P (nil A) → ((x : A) → (xs : List A) → P xs → P (cons A x xs)) → (l : List A) → P l');
    expect(elimOf(src('ind-vec'), 'Vec')).toBe('(A : Type) → (P : (n : Nat) → Vec A n → Type) → P 0 (vnil A) → ((n : Nat) → (x : A) → (xs : Vec A n) → P n xs → P (succ n) (vcons A n x xs)) → (n : Nat) → (v : Vec A n) → P n v');
    // a field that is a function: its induction hypothesis is a function too
    expect(elimOf(src('ind-positivity-bad'), 'T2')).toBe('(P : T2 → Type) → P leaf → ((f : Nat → T2) → ((y : Nat) → P (f y)) → P (branch f)) → (t : T2) → P t');
    // unnamed fields get names from their types
    expect(elimOf('data L : Type where\n  | e : L\n  | c : Nat -> L -> L', 'L')).toBe('(P : L → Type) → P e → ((n : Nat) → (l : L) → P l → P (c n l)) → (x : L) → P x');
  });

  it('computes by ι-reduction', () => {
    expect(result('ind-nat')).toBe('suc (suc (suc (suc (suc (suc zero)))))');
    expect(result('ind-list')).toBe('cons Nat 2 (cons Nat 3 (cons Nat 2 (cons Nat 3 (nil Nat))))');
    expect(result('ind-vec')).toBe('vcons Bool 1 true (vcons Bool 0 true (vnil Bool))');
    const s = `${N}\nlet plus (m n : N) : N = elimN (\\m. N) n (\\k r. suc r) m\nplus (suc zero) zero`;
    const r = runMain(parsePi(s), check(s))!;
    expect(r.steps.map((x) => x.unfolded ? 'δ' : x.rule)).toEqual(['δ', 'β', 'β', 'ι', 'β', 'β', 'ι']);
    // the eliminator computes its target before anything else
    const s2 = `${N}\nlet one : N = suc zero\nelimN (\\n. N) zero (\\k r. (\\x. x) k) one`;
    const r2 = runMain(parsePi(s2), check(s2))!;
    expect(r2.steps.map((x) => x.unfolded ? 'δ' : x.rule)).toEqual(['δ', 'ι', 'β', 'β', 'β']);
    expect(printD(r2.final)).toBe('zero');
  });

  it('computes with unknowns: an eliminator on a variable is stuck', () => {
    const r = check(src('ind-induction'));
    const defs = defsOf(r.ctx);
    const t = parsePi(`${src('ind-induction')}\nplus n zero`).items.at(-1)!.term!;
    const eq = convert(t, { tag: 'Var', name: 'n' }, defs);
    expect(eq.ok).toBe(false);
    expect(eq.premises[0].side).toBe('stuck on n ≠ the variable n');
    const c = parsePi(`${N}\nsuc zero`).items.at(-1)!.term!, z = parsePi(`${N}\nzero`).items.at(-1)!.term!;
    expect(convert(c, z, new Map()).side).toBe('the constructor suc ≠ the constructor zero');
    // η: a constructor waiting for its argument is a function
    const suc = parsePi(`${N}\nsuc`).items.at(-1)!.term!, lam = parsePi(`${N}\n\\x. suc x`).items.at(-1)!.term!;
    expect(convert(suc, lam, new Map()).ok).toBe(true);
    // NbE: the same, with a neutral value waiting on n
    const ev = new Evaluator(defs);
    expect(printValue(ev.eval(t))).toBe('elimN ⟨λm. N⟩ zero ⟨λk. λr. suc r⟩ n');
    expect(printD(nbeNormalize(t, defs))).toBe('elimN (λm. N) zero (λk r. suc r) n');
  });

  it('induction: proofs with a dependent motive, and what computation alone can\'t prove', () => {
    expect(typeOf(src('ind-induction'), 'plusZero')).toBe('(n : N) → EqN (plus n zero) n');
    expect(typeOf(src('ind-induction-bad'), 'tooFast')).toBe('error: reflN n has type EqN n n, but it should have type EqN (plus n zero) n');
    expect(typeOf(src('ind-even'), 'notOne')).toBe('Even 1 → Empty');
    expect(typeOf(`${src('ind-even')}\nlet three : Even 3 = estep 1 ezero`, 'three')).toMatch(/^error: ezero has type Even 0, but it should have type Even 1/);
  });

  it('large elimination: a motive that returns types', () => {
    const s = `${N}\nelimN (\\n. Type) Unit (\\k r. Empty) zero`;
    expect(typeOf(s)).toBe('(λn. Type) zero');
    const d = check(s).items.at(-1)!.derivation!;
    const sides: string[] = [];
    const walk = (x: typeof d) => { if (x.side) sides.push(x.side); x.premises.forEach(walk); };
    walk(d);
    expect(sides).toContain('large elimination: the motive returns types');
    // λ2 has no types that depend on terms
    expect(typeOf(s, null, cornerByName('λ2'))).toMatch(/computes a type from a value: .*\(Type, Kind\)/);
    // a motive that is not a type family at all
    expect(typeOf(`${N}\nelimN (\\n. 0) Unit (\\k r. Empty) zero`)).toMatch(/^error: /);
  });

  it('the positivity check, and the other rules of a declaration', () => {
    const pos = check(src('ind-positivity-bad'));
    expect(itemError(pos.items[0])).toBeTruthy();
    expect(itemError(pos.items[0])!.error).toBe('Tm occurs to the left of an arrow in the type of lam\'s field f, Tm → Tm: a negative occurrence. Tm may only occur as the result of a field\'s type (strict positivity)');
    expect(pos.items[0].cons!.map((c) => !!c.type)).toEqual([false, true]);
    expect(pos.items[0].elim).toBeUndefined();
    expect(itemError(pos.items[1])!.error).toMatch(/^T occurs to the left of two arrows .*: positive, but not strictly positive/);
    expect(errorsOf(pos.items[2])).toEqual([]);
    // nested: rejected by this simple check (Agda, Lean and Rocq accept it)
    expect(typeOf(`${src('ind-list').split('\nlet')[0]}\ndata Rose : Type where\n  | node : List Rose -> Rose`, 'Rose')).toMatch(/Rose occurs inside List Rose/);
    // hidden behind a definition: found after computing
    expect(typeOf('let Neg (A : Type) : Type = A -> Empty\ndata D : Type where\n  | d : Neg D -> D', 'D')).toMatch(/D occurs to the left of an arrow/);
    expect(typeOf(src('ind-box-bad'), 'Box')).toMatch(/^error: the field A of box has type Type, a kind: a constructor can only store values/);
    expect(typeOf('data W : Type where\n  | w : Nat -> Bool', 'W')).toBe('error: the constructor w must build a W: its type must end in W, with the parameters unchanged');
    expect(typeOf('data V (A : Type) : Type where\n  | v : V Nat', 'V')).toMatch(/must end in V A, with the parameters unchanged/);
    expect(typeOf('data D : Nat where', 'D')).toMatch(/^error: /);
    expect(typeOf('data X : Type where\n  | x : X', 'X', LF)).toBe('error: LF has no inductive types: only Type, Π, λ, application, and what the program postulates');
  });

  it('parses declarations, and says what is wrong', () => {
    expect(() => parsePi('data X : Type where\n  | x : X\nlet x : Nat = 0')).toThrow("'x' is already defined");
    expect(() => parsePi('data X : Type where x : X')).toThrow("expected '| name : type', a constructor");
    expect(() => parsePi('data X : Type\n  | x : X')).toThrow(/expected 'where'/);
    expect(() => parsePi('data X where\n  | x : X')).not.toThrow();
    // a name declared by data is a constant, unless a binder hides it
    const p = parsePi('data X : Type where\n  | x : X\nlet f (x : Nat) : Nat = x');
    expect(p.items[1].term!.tag === 'Lam' && p.items[1].term!.body.tag).toBe('Var');
  });

  it('unsafe data: a proof of Empty, and a program that never stops', () => {
    const s = src('ind-paradox');
    const r = check(s);
    expect(r.items.every((it) => it.type)).toBe(true);
    expect(printD(r.items.find((it) => it.name === 'boom')!.type!)).toBe('Empty');
    const run = runMain(parsePi(s), r, 500)!;
    expect(run.done).toBe(false);
    expect(() => nbeNormalize(r.items.at(-1)!.term!, defsOf(r.ctx))).toThrow(NormalizeError);
    // without unsafe, the declaration is rejected
    expect(typeOf(s.replace('unsafe data', 'data'), 'Bad')).toMatch(/Bad occurs to the left of an arrow/);
  });

  it('NbE computes with inductive types, deep ones too', () => {
    const list = src('ind-list').split('\nlet l12')[0];
    let l = 'nil Nat';
    for (let i = 0; i < 150; i++) l = `cons Nat ${i % 3} (${l})`;
    const s = `${list}\nlength Nat (${l})`;
    const r = check(s);
    expect(r.items.every((it) => it.type)).toBe(true);
    expect(printD(nbeNormalize(r.items.at(-1)!.term!, defsOf(r.ctx)))).toBe('150');
  });

  it('the solutions of the exercises check', () => {
    const plus = src('ind-nat').split('\nlet double')[0];
    expect(typeOf(`${plus}\nlet mult (m n : N) : N = elimN (\\m. N) zero (\\k r. plus n r) m\nmult (suc (suc zero)) (suc (suc (suc zero)))`)).toBe('N');
    const tree = 'data Tree : Type where\n  | leaf : Tree\n  | node : (l : Tree) -> (x : Nat) -> (r : Tree) -> Tree';
    const size = `${plus}\n${tree}\nlet size (t : Tree) : N = elimTree (\\t. N) zero (\\l x r a b. suc (plus a b)) t\nsize (node leaf 1 (node leaf 2 leaf))`;
    expect(printD(runMain(parsePi(size), check(size))!.final)).toBe('suc (suc zero)');
    for (const [f, ok] of [['(f : Nat -> D) -> D', true], ['(f : D -> Nat) -> D', false], ['(l : List D) -> D', false], ['(x y : D) -> D', true], ['(f : (Nat -> D) -> Nat) -> D', false]] as const)
      expect(!!item(`${src('ind-list').split('\nlet')[0]}\ndata D : Type where\n  | k : ${f}`, 'D').type, f).toBe(ok);
    expect(elimOf(tree, 'Tree')).toBe('(P : Tree → Type) → P leaf → ((l : Tree) → (x : Nat) → (r : Tree) → P l → P r → P (node l x r)) → (t : Tree) → P t');
    const vec = src('ind-vec').split('\nlet append')[0];
    expect(typeOf(`${vec}\nlet Head (A : Type) (n : Nat) : Type = natrec n of 0 => Unit | succ k, r => A\nlet vhead (A : Type) (n : Nat) (v : Vec A (succ n)) : A =\n  elimVec A (\\m v. Head A m) unit (\\k x xs r. x) (succ n) v`, 'vhead')).toBe('(A : Type) → (n : Nat) → Vec A (succ n) → A');
    const halves = `${N}\nlet halves (n : N) : N * N =\n  elimN (\\n. N * N) (zero, zero) (\\k r. (snd r, suc (fst r))) n\nlet half (n : N) : N = fst (halves n)\nhalf (suc (suc (suc (suc (suc zero)))))`;
    expect(typeOf(halves)).toBe('N');
    expect(printD(runMain(parsePi(halves), check(halves))!.final)).toBe('suc (suc zero)');
    const b = src('ind-zoo').split('\n-- No constructor')[0];
    expect(typeOf(`${b}\npostulate Q : B -> Type\nlet nn (b : B) (q : Q b) : Q (not (not b)) = q`, 'nn')).toMatch(/^error: q has type Q b, but it should have type Q \(not \(not b\)\)/);
    expect(typeOf(`${b}\npostulate Q : B -> Type\nlet nn (b : B) : Q b -> Q (not (not b)) =\n  elimB (\\b. Q b -> Q (not (not b))) (\\q. q) (\\q. q) b`, 'nn')).toBe('(b : B) → Q b → Q (not (not b))');
  });
});
