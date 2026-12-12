import { describe, expect, it } from 'vitest';
import { DEP_EXAMPLES, depExampleById } from './examples';
import { type DTerm, NormalizeError, alphaEq, checkPi, checkPiSource, cornerByName, defsOf, itemError, normalize, parsePi, parsePiTerm, printD } from './pi';
import { Evaluator, convert, eqNodes, nbeEqual, nbeNormalize, printValue, readBack, vvar } from './nbe';

const src = (id: string) => depExampleById(id)!.source;
const errors = (s: string) => checkPiSource(s).items.map((it) => it.type ? null : `${it.name}: ${itemError(it)?.error}`).filter(Boolean);
const PLUS = new Map([['plus', parsePiTerm('\\m n. natrec m of 0 => n | succ k, r => succ r')]]);
const conv = (a: string, b: string, defs = PLUS) => convert(parsePiTerm(a), parsePiTerm(b), defs);
const nf = (t: string, defs = PLUS) => printD(nbeNormalize(parsePiTerm(t), defs));
/** Every example, checked in its corner. */
const checked = DEP_EXAMPLES.map((e) => ({ e, r: checkPi(parsePi(e.source), cornerByName(e.corner ?? 'λP')!) }));

describe('chapter 19: deciding equality', () => {
  it('checks every example of the chapter, and rejects the bad ones', () => {
    const ex = DEP_EXAMPLES.filter((e) => e.id.startsWith('nbe-'));
    expect(ex.length).toBe(5);
    for (const e of ex) {
      const errs = errors(e.source);
      if (e.id.endsWith('-bad')) expect(errs.length, e.id).toBe(2);
      else expect(errs, e.id).toEqual([]);
    }
  });

  it('computes with unknowns until it is stuck on one', () => {
    expect(conv('plus 0 n', 'n').ok).toBe(true);
    expect(conv('plus 2 n', 'succ (succ n)').ok).toBe(true);
    const stuck = conv('plus n 0', 'n');
    expect(stuck.ok).toBe(false);
    // plus n 0 computes to a natrec on n, a neutral term, which can't be compared with the variable n
    expect(stuck.rule).toBe('≡-Whnf');
    expect(printD(stuck.premises[0].left)).toBe('natrec n of 0 ⇒ 0 | succ k, r ⇒ succ r');
    expect(stuck.premises[0].side).toBe('stuck on n ≠ the variable n');
  });

  it('compares heads, and stops at the first difference', () => {
    const n = conv('plus (succ m) n', 'succ (plus m n)');
    expect(eqNodes(n).map((x) => x.rule)).toEqual(['≡-Whnf', '≡-Succ', '≡-Whnf', '≡-Refl']);
    expect(conv('Nat', 'Bool').side).toBe('Nat ≠ Bool');
    expect(conv('0', 'succ m').side).toBe('0 ≠ succ');
    // the domains differ: the codomains are not looked at
    const pis = conv('(x : Nat) -> Bool', '(x : Bool) -> Bool');
    expect(pis.premises.length).toBe(1);
    // the same neutral head, with different arguments
    expect(conv('f 1 2', 'f 1 3').ok).toBe(false);
    expect(conv('f 1 2', 'f (plus 1 0) (plus 0 2)').ok).toBe(true);
    // bound variables: the same fresh variable on both sides
    expect(conv('\\x. plus 0 x', '\\y. y').ok).toBe(true);
    expect(conv('(n : Nat) -> P (plus 0 n)', '(m : Nat) -> P m').ok).toBe(true);
  });

  it('knows η, which comparing normal forms does not', () => {
    expect(conv('f', '\\x. f x').ok).toBe(true);
    expect(conv('\\x. f x', 'f').rule).toBe('≡-η');
    expect(conv('p', '(fst p, snd p)').rule).toBe('≡-η×');
    expect(conv('f', '\\x. g x').ok).toBe(false);
    expect(conv('\\x. x', '0').ok).toBe(false);
    // η for Unit needs types: the algorithm can't see that a variable of type Unit is unit
    expect(conv('u', 'unit').ok).toBe(false);
    const r = checkPiSource(src('nbe-eta'));
    for (const c of r.convs) expect(alphaEq(c.nfFound!, c.nfExpected!)).toBe(false);
    expect(r.convs.every((c) => c.ok)).toBe(true);
  });

  it('agrees with comparing normal forms on every example of the book', () => {
    let n = 0;
    for (const { e, r } of checked) {
      for (const c of r.convs) {
        if (!c.eq || e.id === 'nbe-eta' || !c.nfFound || !c.nfExpected) continue;
        n++;
        expect(c.eq.ok, `${e.id}: ${printD(c.found)} ≡ ${printD(c.expected)}`).toBe(alphaEq(c.nfFound, c.nfExpected));
      }
    }
    expect(n).toBeGreaterThan(40);
  });
});

describe('chapter 19: normalization by evaluation', () => {
  it('evaluates open terms into values with neutral parts', () => {
    const ev = new Evaluator(PLUS);
    expect(printValue(ev.eval(parsePiTerm('plus 0 n')))).toBe('n');
    expect(printValue(ev.eval(parsePiTerm('plus 2 n')))).toBe('succ (succ n)');
    expect(printValue(ev.eval(parsePiTerm('plus n 2')))).toBe('natrec n of 0 ⇒ 2 | succ k, r ⇒ succ r');
    expect(printValue(ev.eval(parsePiTerm('\\x. plus x n')))).toBe('⟨λx. plus x n⟩');
    const env = new Map([['n', ev.eval(parsePiTerm('3'))]]);
    expect(printValue(ev.eval(parsePiTerm('\\x. plus x n'), env))).toBe('⟨λx. plus x n [n ↦ 3]⟩');
    // reading back a closure: run it on a fresh variable
    const f = ev.eval(parsePiTerm('\\x. plus 1 x'));
    expect(f.tag === 'VLam' && printValue(ev.instantiate(f.body, vvar('x')))).toBe('succ x');
    expect(printD(readBack(ev, f, new Set(['plus'])))).toBe('λx. succ x');
  });

  it('normalizes like the stepper, on small terms', () => {
    expect(nf('plus 2 3')).toBe('5');
    expect(nf('\\n. plus n 2')).toBe('λn. natrec n of 0 ⇒ 2 | succ k, r ⇒ succ r');
    expect(nf('(\\x. \\y. x) y', new Map())).toBe("λy'. y");
    expect(nf('fst (if b then (1, 2) else (3, 4))', new Map())).toBe('fst (if b then (1, 2) else (3, 4))');
  });

  it('normalizes like the stepper, on every example of the book', () => {
    let n = 0;
    for (const { e, r } of checked) {
      const defs = defsOf(r.ctx);
      for (const it of r.items) {
        for (const t of [it.type, it.kind === 'main' && it.type ? it.term : null]) {
          if (!t) continue;
          n++;
          // a program that never stops (chapter 20's unsafe data): both must give up
          const attempt = (f: () => DTerm) => { try { return f(); } catch (err) { if (err instanceof NormalizeError) return null; throw err; } };
          const a = attempt(() => nbeNormalize(t, defs)), b = attempt(() => normalize(t, defs));
          if (!a || !b) { expect(a, `${e.id}: ${printD(t)}`).toBe(b); expect(e.id).toBe('ind-paradox'); continue; }
          expect(alphaEq(a, b), `${e.id}: ${printD(t)}`).toBe(true);
        }
      }
    }
    expect(n).toBeGreaterThan(200);
  });

  it('decides equality like the algorithm on terms, on every example of the book', () => {
    for (const { e, r } of checked) {
      for (const c of r.convs) {
        if (!c.eq) continue;
        expect(nbeEqual(c.found, c.expected, defsOf(c.ctx)), `${e.id}: ${printD(c.found)} ≡ ${printD(c.expected)}`).toBe(c.eq.ok);
      }
    }
    expect(nbeEqual(parsePiTerm('f'), parsePiTerm('\\x. f x'), new Map())).toBe(true);
    expect(nbeEqual(parsePiTerm('plus n 0'), parsePiTerm('n'), PLUS)).toBe(false);
  });

  it('evaluates the chapter\'s last example', () => {
    const r = checkPiSource(src('nbe-eval'));
    const main = r.items.at(-1)!.term!;
    expect(printD(nbeNormalize(main, defsOf(r.ctx)))).toBe('λn. Nat × Nat × (natrec n of 0 ⇒ Unit | succ k, V ⇒ Nat × V)');
  });
});
