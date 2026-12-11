import { describe, expect, it } from 'vitest';
import { DEP_EXAMPLES, depExampleById } from './examples';
import { LF, LP, checkPi, checkPiSource, cornerByName, itemError, parsePi, printD } from './pi';
import { canonicalForms } from './lf';

const src = (id: string) => depExampleById(id)!.source;
const errors = (s: string, c = LF) => checkPiSource(s, c).items.map((it) => it.type ? null : `${it.name}: ${itemError(it)?.error}`).filter(Boolean);
/** The canonical terms of the program's last line, printed. */
const canon = (s: string, size: number) => {
  const p = parsePi(s);
  const r = checkPi({ items: p.items.filter((i) => i.kind !== 'main') }, LF);
  const main = p.items.find((i) => i.kind === 'main')!.term!;
  const c = canonicalForms(r.ctx, main, size, 200);
  return { ...c, printed: c.terms.map((t) => printD(t.term)) };
};
/** A program with its last line replaced. */
const ending = (id: string, last: string) => src(id).trimEnd().split('\n').slice(0, -1).join('\n') + '\n' + last + '\n';

const UNTYPED = `
postulate tm : Type
postulate lam : (tm -> tm) -> tm
postulate app : tm -> tm -> tm
tm
`;

describe('chapter 18: the logical framework', () => {
  it('checks every example of the chapter, and rejects the bad ones', () => {
    const ex = DEP_EXAMPLES.filter((e) => e.id.startsWith('lf-'));
    expect(ex.length).toBeGreaterThan(6);
    for (const e of ex) {
      const errs = errors(e.source, cornerByName(e.corner ?? 'λP')!);
      if (e.id.endsWith('-bad')) expect(errs.length, e.id).toBeGreaterThan(0);
      else expect(errs, e.id).toEqual([]);
    }
  });

  it('has nothing built in', () => {
    expect(errors(src('lf-builtin-bad'))[0]).toMatch(/LF has no Nat/);
    // the same programs are fine in λP
    expect(errors(src('lf-builtin-bad'), LP)).toEqual([]);
    expect(errors('postulate b : Bool', LF)[0]).toMatch(/LF has no Bool/);
    expect(errors('let p : Unit = unit', LF)[0]).toMatch(/LF has no Unit/);
    expect(errors('postulate A : Type\nlet P : Type = (x : A) * A', LF)[0]).toMatch(/LF has no Σ types/);
  });

  it('rejects an exotic term in LF, which λP accepts', () => {
    expect(errors(src('lf-exotic'), LP)).toEqual([]);
    expect(errors(src('lf-exotic'), LF)[0]).toMatch(/LF has no Bool/);
  });

  it('finds wrong derivations and wrong proof cases', () => {
    expect(errors(src('lf-typing-bad'))).toEqual(['deriv: d has type Of x nat, but it should have type Of ((λx. s x) x) nat (which computes to Of (s x) nat)']);
    expect(errors(src('lf-pres-bad'))).toEqual(['presBeta: dv has type Of v t1, but it should have type Of (e v) t2']);
  });

  it('lists the canonical terms of the untyped λ-calculus: adequacy, by counting', () => {
    const r = canon(UNTYPED, 4);
    const count = (n: number) => r.terms.filter((t) => t.size === n).length;
    expect([1, 2, 3, 4].map(count)).toEqual([0, 1, 2, 4]);
    expect(r.printed).toContain('lam (λx. app x x)');
    expect(r.partial).toBe(false);
  });

  it('lists the syntax of the simply typed λ-calculus, typed or not', () => {
    const r = canon(src('lf-hoas'), 3);
    expect(r.printed).toEqual(['z', 's z', 'app z z', 'lam nat (λx. x)', 'lam nat (λx. z)', 's (s z)']);
  });

  it('finds exactly one derivation of a true judgment, and none of a false one', () => {
    expect(canon(src('lf-even'), 10).printed).toEqual(['evenSS (s (s z)) (evenSS z evenZ)']);
    expect(canon(ending('lf-even', 'Even (s (s (s z)))'), 12).printed).toEqual([]);
    expect(canon(src('lf-plus'), 30).printed).toEqual(['plusS (s z) (s (s z)) (s (s (s z))) (plusS z (s (s z)) (s (s z)) (plusZ (s (s z))))']);
    expect(canon(ending('lf-plus', 'Plus two two (s two)'), 30).printed).toEqual([]);
  });

  it('finds the typing derivation of a term, and none for an ill-typed one', () => {
    const r = canon(src('lf-typing'), 20);
    expect(r.printed).toEqual(['ofApp nat nat (lam nat (λx. s x)) z (ofLam nat nat (λx. s x) (λx d. ofS x d)) ofZ']);
    expect(canon(ending('lf-typing', 'Of (app z z) nat'), 20).printed).toEqual([]);
    expect(canon(ending('lf-typing', 'Of (lam nat (\\x. x)) (arr nat nat)'), 10).printed).toEqual(['ofLam nat nat (λx. x) (λx d. d)']);
  });

  it('finds derivations under hypotheses, and in nested λs', () => {
    expect(canon(ending('lf-typing', '(f : tm) -> Of f (arr nat nat) -> Of (app f z) nat'), 10).printed).toEqual(['λf d. ofApp nat nat f z d ofZ']);
    const twice = canon(ending('lf-typing', 'Of (lam (arr nat nat) (\\f. lam nat (\\x. app f (app f x)))) (arr (arr nat nat) (arr nat nat))'), 40);
    expect(twice.printed).toHaveLength(1);
    expect(twice.printed[0]).toMatch(/^ofLam \(arr nat nat\) \(arr nat nat\)/);
  });

  it('finds the case of preservation that applies', () => {
    const goal = 'Pres (app (lam nat (\\x. s x)) z) (s z) nat (stepBeta nat (\\x. s x) z) (ofApp nat nat (lam nat (\\x. s x)) z (ofLam nat nat (\\x. s x) (\\x d. ofS x d)) ofZ) (ofS z ofZ)';
    const r = canon(src('lf-pres') + goal + '\n', 40);
    expect(r.printed).toHaveLength(1);
    expect(r.printed[0]).toMatch(/^presBeta nat nat/);
  });

  describe('the solutions of the exercises', () => {
    const NAT = src('lf-even').split('\n-- A judgment')[0];
    it('1: odd numbers, and even and odd together', () => {
      const one = `${ending('lf-even', '')}
postulate Odd : nat -> Type
postulate oddOne : Odd (s z)
postulate oddSS : (n : nat) -> Odd n -> Odd (s (s n))
let threeOdd : Odd (s (s (s z))) = oddSS (s z) oddOne
`;
      expect(errors(one)).toEqual([]);
      const both = `${NAT}
postulate Even : nat -> Type
postulate Odd : nat -> Type
postulate evenZ : Even z
postulate evenS : (n : nat) -> Odd n -> Even (s n)
postulate oddS : (n : nat) -> Even n -> Odd (s n)
let fourEven : Even (s (s (s (s z)))) =
  evenS (s (s (s z))) (oddS (s (s z)) (evenS (s z) (oddS z evenZ)))
Even (s (s (s (s z))))
`;
      expect(errors(both)).toEqual([]);
      expect(canon(both, 16).printed).toEqual(['evenS (s (s (s z))) (oddS (s (s z)) (evenS (s z) (oddS z evenZ)))']);
    });
    it('2: multiplication', () => {
      const p = `${src('lf-plus').trimEnd().split('\n').slice(0, -2).join('\n')}
postulate Times : nat -> nat -> nat -> Type
postulate timesZ : (n : nat) -> Times z n z
postulate timesS : (m n p q : nat) -> Times m n p -> Plus p n q -> Times (s m) n q

let oneTwo : Times (s z) two two =
  timesS z two z two (timesZ two) (plusZ two)
let twoTwoT : Times two two (s (s two)) =
  timesS (s z) two two (s (s two)) oneTwo twoTwo
Times two two (s (s two))
`;
      expect(errors(p)).toEqual([]);
      const r = canon(p, 60);
      expect(r.printed).toHaveLength(1);
      expect(r.terms[0].size).toBe(53);
    });
    it('3: let', () => {
      const p = `${ending('lf-typing', '')}
postulate letin : tm -> (tm -> tm) -> tm
postulate ofLet : (t1 t2 : tp) -> (e1 : tm) -> (e2 : tm -> tm)
  -> Of e1 t1 -> ((x : tm) -> Of x t1 -> Of (e2 x) t2)
  -> Of (letin e1 e2) t2
let d2 : Of (letin z (\\x. s x)) nat =
  ofLet nat nat z (\\x. s x) ofZ (\\x d. ofS x d)
postulate Step : tm -> tm -> Type
postulate stepLet : (e1 : tm) -> (e2 : tm -> tm) -> Step (letin e1 e2) (e2 e1)
postulate Pres : (e e' : tm) -> (t : tp) -> Step e e' -> Of e t -> Of e' t -> Type
postulate presLet : (t1 t2 : tp) -> (e1 : tm) -> (e2 : tm -> tm)
  -> (d1 : Of e1 t1) -> (d2 : (x : tm) -> Of x t1 -> Of (e2 x) t2)
  -> Pres (letin e1 e2) (e2 e1) t2 (stepLet e1 e2) (ofLet t1 t2 e1 e2 d1 d2) (d2 e1 d1)
`;
      expect(errors(p)).toEqual([]);
    });
    it('4: a bad rule breaks preservation', () => {
      const p = (last: string) => ending('lf-typing', `postulate ofAny : (e : tm) -> Of e (arr nat nat)\n${last}`);
      expect(canon(p('Of (app (lam nat (\\x. lam nat (\\y. y))) z) nat'), 20).printed).toHaveLength(1);
      expect(canon(p('Of (lam nat (\\y. y)) nat'), 20).printed).toEqual([]);
    });
    it('5: size as a relation', () => {
      const p = ending('lf-typing', `postulate num : Type
postulate nz : num
postulate ns : num -> num
postulate Add : num -> num -> num -> Type
postulate addZ : (n : num) -> Add nz n n
postulate addS : (m n p : num) -> Add m n p -> Add (ns m) n (ns p)

postulate Size : tm -> num -> Type
postulate sizeZ : Size z (ns nz)
postulate sizeS : (e : tm) -> (n : num) -> Size e n -> Size (s e) (ns n)
postulate sizeApp : (e1 e2 : tm) -> (n1 n2 n : num)
  -> Size e1 n1 -> Size e2 n2 -> Add n1 n2 n -> Size (app e1 e2) (ns n)
postulate sizeLam : (t : tp) -> (e : tm -> tm) -> (n : num)
  -> ((x : tm) -> Size x (ns nz) -> Size (e x) n)
  -> Size (lam t e) (ns n)
Size (lam nat (\\x. s x)) (ns (ns (ns nz)))`);
      expect(errors(p)).toEqual([]);
      expect(canon(p, 20).printed).toEqual(['sizeLam nat (λx. s x) (ns (ns nz)) (λx d. sizeS x (ns nz) d)']);
    });
  });
});
