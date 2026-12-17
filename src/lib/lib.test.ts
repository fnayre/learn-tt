import { describe, expect, it } from 'vitest';
import { applyRule, hint, isComplete, openNode, type GameNode, GAME_RULES } from './builder';
import { decodeBool, decodeNumeral, deBruijn, readBack } from './church';
import { type Strategy, evaluate, run, step, STRATEGIES } from './eval';
import { EXAMPLES, RULE_PUZZLES, SAFETY_PROGRAMS, exampleById } from './examples';
import { parseProgram, parseTerm, parseType, tryParse } from './parser';
import { print, printMarked, printProp, printSegments, printType } from './print';
import { cps, runnable, substType, withIdentity } from './cps';
import { applyTactic, autoProve, classicallyValid, hintFor, isComplete as proofComplete, namesIn, newProof, openGoals, proofTerm, provable, tacticsFor } from './prover';
import { BUGS, NO_BUGS } from './bugs';
import { contract, explore, inlineDefs, measure, measureLess, redexes, turingChoice, typeDegree } from './normalize';
import { audit, auditTerm, randomProgram, rng as srng, search } from './soundness';
import { type Term, type Type, Bool, Empty, Nat, alphaEq, app, arrow, freeVars, lam, size, subst, typeEq, v } from './syntax';
import { checkProgram, derive, firstError, typeOf } from './typecheck';
import { foldAliases } from './print';
import { erase, substTy, substTyInTerm, tvar } from './syntax';
import { etaReduce, formulaInline, freeTheorem, inhabitants, normalForm, printFormula, testTheorem, whichInhabitant } from './param';
import { encodeProgram, encodeType, hasExists, observe, packageGroups, signature } from './exists';
import { betaNormal, checkTypeDefs, defsMap, equiv, firstKindError, foldDefs, kinding, normalize, typeSteps, whnf } from './kinds';
import { printKind, printTypeMarked } from './print';
import { canonicalScheme, ftv, generate, globalSchemes, greek, inferProgram, inferTerm, isInstance, printScheme, solve, solvedType } from './infer';

const defsOf = (src: string, level: 'untyped' | 'stlc' = 'untyped') => {
  const p = parseProgram(src, level);
  return { defs: new Map(p.defs.map((d) => [d.name, d.term])), main: p.main!.term };
};

describe('parser and printer', () => {
  it('parses λ with several binders and prints it back', () => {
    const t = parseTerm('\\f x. f (f x)', 'untyped');
    expect(print(t)).toBe('λf x. f (f x)');
    expect(print(t, { ascii: true })).toBe('\\f x. f (f x)');
  });

  it('application is left-associative, λ extends right', () => {
    const t = parseTerm('\\a b c. a b c', 'untyped');
    expect(t.tag === 'Lam' && t.body.tag === 'Lam' && t.body.body.tag === 'Lam' && t.body.body.body.tag === 'App' && t.body.body.body.fn.tag === 'App').toBe(true);
    expect(print(app(lam('x', v('x')), lam('y', v('y'))))).toBe('(λx. x) (λy. y)');
    expect(print(app(v('f'), app(v('g'), v('x'))))).toBe('f (g x)');
  });

  it('round-trips printed terms', () => {
    for (const src of ['\\x:Nat->Nat. \\y:Nat. x (x y)', 'if iszero 0 then succ 2 else pred 1', '(\\x:Bool. x) true', '\\f:(Nat->Nat)->Nat. f (\\n:Nat. n)']) {
      const t = parseTerm(src, 'stlc');
      expect(alphaEq(parseTerm(print(t, { ascii: true }), 'stlc'), t)).toBe(true);
    }
  });

  it('numerals: naturals in stlc, Church numerals in the untyped calculus', () => {
    expect(print(parseTerm('3', 'stlc'))).toBe('3');
    expect(print(parseTerm('3', 'untyped'))).toBe('λf x. f (f (f x))');
  });

  it('types', () => {
    expect(printType(parseType('(Nat -> Bool) -> Nat -> Bool'))).toBe('(Nat → Bool) → Nat → Bool');
    expect(typeEq(parseType('Nat -> Nat -> Nat'), arrow(Nat, arrow(Nat, Nat)))).toBe(true);
  });

  it('reports errors with a position', () => {
    const r = tryParse('let x = \\y y', 'untyped');
    expect(r.ok).toBe(false);
    if (!r.ok) expect(r.error.line).toBe(1);
    expect(tryParse('x', 'untyped').ok).toBe(false); // unbound
    expect(tryParse('\\x:Nat. x', 'untyped').ok).toBe(false); // annotation in untyped
    expect(tryParse('\\x. x', 'arith').ok).toBe(false);
    expect(tryParse('let a = 1\n  let b = 2', 'stlc').ok).toBe(false);
  });

  it('items are separated by layout', () => {
    const p = parseProgram('let f = \\x:Nat.\n  succ x\n-- comment\nf 1', 'stlc');
    expect(p.defs.map((d) => d.name)).toEqual(['f']);
    expect(p.main?.line).toBe(4);
  });

  it('marks a subterm', () => {
    const t = parseTerm('succ (pred (succ 0))', 'arith');
    const m = printMarked(t, [0]);
    expect(m.text.slice(m.start, m.end)).toBe('(pred 1)');
  });

  it('every example parses', () => {
    for (const e of EXAMPLES) expect(tryParse(e.source, e.level).ok, e.id).toBe(true);
  });
});

describe('substitution', () => {
  it('avoids capture by renaming', () => {
    const t = lam('y', v('x')); // λy. x
    const renamings: { from: string; to: string }[] = [];
    const r = subst(t, 'x', v('y'), renamings); // [x ↦ y] λy. x
    expect(print(r)).toBe('λy₁. y');
    expect(renamings).toEqual([{ from: 'y', to: 'y₁' }]);
  });

  it('respects shadowing', () => {
    expect(print(subst(lam('x', v('x')), 'x', v('z')))).toBe('λx. x');
  });

  it('free variables and α-equivalence', () => {
    expect([...freeVars(lam('x', app(v('y'), v('x'))))]).toEqual(['y']);
    expect(alphaEq(lam('x', v('x')), lam('y', v('y')))).toBe(true);
    expect(alphaEq(lam('x', lam('y', v('x'))), lam('x', lam('y', v('y'))))).toBe(false);
  });
});

describe('evaluation', () => {
  it('arith: step-by-step with named rules', () => {
    const t = parseTerm('if iszero (pred 1) then succ 0 else 0', 'arith');
    const s = step(t, 'cbv')!;
    expect(s.rules).toEqual(['E-If', 'E-IsZero', 'E-PredSucc']);
    const r = run(t, 'cbv');
    expect(r.outcome).toBe('value');
    expect(print(r.final)).toBe('1');
  });

  it('arith: stuck terms', () => {
    const r = run(parseTerm('succ (if iszero 0 then false else 1)', 'arith'), 'cbv');
    expect(r.outcome).toBe('stuck');
    expect(print(r.final)).toBe('succ false');
    expect(r.stuckAt).toEqual([]);
  });

  it('Ω diverges under every strategy', () => {
    const { defs, main } = defsOf(exampleById('lc-omega')!.source);
    for (const { id } of STRATEGIES) expect(run(main, id, defs, { maxSteps: 200 }).outcome).toBe('diverged');
  });

  it('strategies disagree on K I Ω', () => {
    const { defs, main } = defsOf(exampleById('lc-lazy')!.source);
    const outcome = (s: Strategy) => run(main, s, defs, { maxSteps: 300 }).outcome;
    expect(outcome('cbv')).toBe('diverged');
    expect(outcome('applicative')).toBe('diverged');
    expect(outcome('cbn')).toBe('value');
    expect(outcome('normal')).toBe('normal');
  });

  it('capture-avoiding substitution under λ', () => {
    const { defs, main } = defsOf(exampleById('lc-capture')!.source);
    const r = run(main, 'normal', defs);
    expect(print(r.final)).toBe('λy y₁. y');
    expect(r.steps[0].renamings).toEqual([{ from: 'y', to: 'y₁' }]);
  });

  it('Church encodings compute', () => {
    const value = (id: string, strategy: Strategy = 'normal') => {
      const { defs, main } = defsOf(exampleById(id)!.source);
      const r = run(main, strategy, defs, { maxSteps: 20000, maxSize: 20000 });
      return { r, defs };
    };
    expect(decodeBool(value('lc-bools').r.final)).toBe(true);
    expect(decodeNumeral(value('lc-numerals').r.final)).toBe(8);
    expect(decodeNumeral(value('lc-pairs').r.final)).toBe(2);
    expect(decodeNumeral(value('lc-pred').r.final)).toBe(2);
    const fact = value('lc-fact');
    expect(fact.r.outcome).toBe('normal');
    expect(decodeNumeral(fact.r.final)).toBe(6);
    expect(readBack(fact.r.final, fact.defs)).toContain('the Church numeral 6');
  });

  it('Y loops under call-by-value, Z does not', () => {
    const { defs, main } = defsOf(exampleById('lc-fact')!.source);
    expect(run(main, 'cbv', defs, { maxSteps: 3000 }).outcome).not.toBe('value');
    const z = defsOf(exampleById('lc-fact-cbv')!.source);
    const r = run(z.main, 'cbv', z.defs, { maxSteps: 20000, maxSize: 20000 });
    expect(r.outcome).toBe('value');
    const nf = run(r.final, 'normal', z.defs, { maxSteps: 20000, maxSize: 20000 });
    expect(decodeNumeral(nf.final)).toBe(6);
  });

  it('readBack recognizes definitions', () => {
    const { defs } = defsOf(exampleById('lc-bools')!.source);
    expect(readBack(lam('a', lam('b', v('b'))), defs)).toEqual(['the Church numeral 0', 'the Church boolean false', 'the same as `false`']);
  });

  it('de Bruijn indices', () => {
    expect(deBruijn(parseTerm('\\f x. f (f x)', 'untyped'))).toBe('λ. λ. 1 (1 0)');
    expect(deBruijn(parseTerm('\\x. \\y. x', 'untyped'))).toBe(deBruijn(parseTerm('\\a. \\b. a', 'untyped')));
  });

  it('STLC evaluation is call-by-value with δ-steps', () => {
    const { defs, main } = defsOf(exampleById('st-twice')!.source, 'stlc');
    const r = run(main, 'cbv', defs);
    expect(r.outcome).toBe('value');
    expect(print(r.final)).toBe('5');
    expect(r.steps.some((s) => s.unfolded === 'add2')).toBe(true);
  });
});

describe('type checking', () => {
  const ty = (src: string, level: 'arith' | 'stlc' = 'stlc') => {
    const t = typeOf(parseTerm(src, level));
    return t && printType(t);
  };

  it('arith', () => {
    expect(ty('if iszero 0 then 1 else 2', 'arith')).toBe('Nat');
    expect(ty('iszero (pred 0)', 'arith')).toBe('Bool');
    expect(ty('succ true', 'arith')).toBe(null);
    expect(ty('if true then 0 else false', 'arith')).toBe(null);
  });

  it('stlc', () => {
    expect(ty('\\f:Nat->Nat. \\x:Nat. f (f x)')).toBe('(Nat → Nat) → Nat → Nat');
    expect(ty('(\\x:Nat. iszero x) 0')).toBe('Bool');
    expect(ty('\\x:Nat->Nat. x x')).toBe(null);
  });

  it('derivations have one node per rule and locate errors', () => {
    const d = derive(parseTerm('(\\x:Nat. succ x) true', 'stlc'));
    expect(d.rule).toBe('T-App');
    expect(d.premises.map((p) => p.rule)).toEqual(['T-Abs', 'T-True']);
    expect(d.premises[0].premises[0].premises[0].side).toBe('x:Nat ∈ Γ');
    expect(firstError(d)?.error).toMatch(/expects an argument of type Nat/);
  });

  it('programs: definitions are typed in order', () => {
    for (const id of ['st-twice', 'st-bool', 'st-compose', 'st-k']) {
      const res = checkProgram(parseProgram(exampleById(id)!.source, 'stlc'));
      expect(res.every((r) => r.type), id).toBe(true);
    }
    const bad = checkProgram(parseProgram(exampleById('st-goes-wrong')!.source, 'stlc'));
    expect(bad[0].type).toBe(null);
    expect(firstError(bad[1].derivation)?.error).toMatch(/definition has an error/);
  });
});

// ---------- soundness, tested: well-typed terms don't get stuck ----------

function rng(seed: number) {
  return () => { seed = (seed * 1103515245 + 12345) & 0x7fffffff; return seed / 0x7fffffff; };
}

function randomTerm(r: () => number, depth: number, ctx: string[]): Term {
  const k = depth <= 0 ? Math.floor(r() * 4) : Math.floor(r() * 10);
  const sub = () => randomTerm(r, depth - 1, ctx);
  switch (k) {
    case 0: return { tag: 'True' };
    case 1: return { tag: 'False' };
    case 2: return { tag: 'Zero' };
    case 3: return ctx.length ? v(ctx[Math.floor(r() * ctx.length)]) : { tag: 'Zero' };
    case 4: return { tag: 'Succ', arg: sub() };
    case 5: return { tag: 'Pred', arg: sub() };
    case 6: return { tag: 'IsZero', arg: sub() };
    case 7: return { tag: 'If', cond: sub(), then: sub(), else: sub() };
    case 8: {
      const x = `x${ctx.length}`;
      const T: Type = [Nat, Bool, arrow(Nat, Nat)][Math.floor(r() * 3)];
      return lam(x, randomTerm(r, depth - 1, [...ctx, x]), T);
    }
    default: return app(sub(), sub());
  }
}

describe('soundness (randomized)', () => {
  it('closed well-typed terms evaluate to a value of the same type', () => {
    const r = rng(42);
    let typed = 0;
    for (let i = 0; i < 4000; i++) {
      const t = randomTerm(r, 5, []);
      const T = typeOf(t);
      if (!T) continue;
      typed++;
      const res = run(t, 'cbv', new Map(), { maxSteps: 2000 });
      expect(res.outcome, print(t)).toBe('value');
      // preservation: every intermediate term has the same type
      for (const s of res.steps) expect(typeEq(typeOf(s.after)!, T), print(s.after)).toBe(true);
    }
    expect(typed).toBeGreaterThan(200);
  });
});

describe('the rule game', () => {
  const solve = (n: GameNode): boolean => {
    const h = hint(n.goal);
    const res = applyRule(n.goal, h.rule, h.argType);
    if (!res.ok) return false;
    n.rule = h.rule;
    n.children = res.premises.map(openNode);
    return n.children.every(solve);
  };

  it('the hints solve every provable puzzle, and fail on the unprovable one', () => {
    for (const { term, type } of RULE_PUZZLES) {
      const goal = { ctx: [], term: parseTerm(term, 'stlc'), type: parseType(type) };
      const n = openNode(goal);
      const provable = typeOf(goal.term) !== null && typeEq(typeOf(goal.term)!, goal.type);
      expect(solve(n) && isComplete(n), term).toBe(provable);
    }
  });

  it('wrong rules are rejected with a reason', () => {
    const goal = { ctx: [], term: parseTerm('succ 0', 'stlc'), type: Bool };
    const r = applyRule(goal, 'T-Succ');
    expect(r.ok).toBe(false);
    if (!r.ok) expect(r.reason).toMatch(/goal asks for Bool/);
    for (const rule of GAME_RULES.filter((x) => x !== 'T-Succ')) expect(applyRule(goal, rule).ok).toBe(false);
  });

  it('T-App asks for the argument type', () => {
    const goal = { ctx: [], term: parseTerm('(\\x:Nat. x) 0', 'stlc'), type: Nat };
    const r = applyRule(goal, 'T-App');
    expect(r.ok === false && r.needsArgType).toBe(true);
    const r2 = applyRule(goal, 'T-App', Nat);
    expect(r2.ok && r2.premises.map((p) => printType(p.type))).toEqual(['Nat → Nat', 'Nat']);
  });
});

describe('safety grid programs', () => {
  it('every program parses, and none is well typed and stuck', () => {
    for (const src of SAFETY_PROGRAMS) {
      const t = parseTerm(src, 'arith');
      const stuck = run(t, 'cbv').outcome === 'stuck';
      const typed = typeOf(t) !== null;
      expect(typed && stuck, src).toBe(false);
    }
  });
});


// ---------- chapter 4: data, let, fix ----------

describe('the data level', () => {
  const ev = (src: string) => {
    const p = parseProgram(src, 'data');
    return run(p.main!.term, 'cbv', new Map(p.defs.map((d) => [d.name, d.term])));
  };

  it('parses and prints back every new construct', () => {
    for (const src of [
      '(1, true)', 'fst (1, true)', 'snd p', 'unit', '{x = 1, y = true}', '{}', 'p.x', '(f p).x.y',
      'inl 0 as Nat + Bool', 'inr (f x) as Nat + Bool', 'case s of inl x ⇒ x | inr y ⇒ 0',
      'let x = 1 in succ x', 'fix (λf:Nat → Nat. f)', 'f (inl 0 as Nat + Unit)', 'λp:Nat × Bool. fst p',
      'λr:{x: Nat, y: Nat × Nat}. r.y', 'λs:Nat + Bool × Nat → Unit. s',
    ]) {
      expect(print(parseTerm(src, 'data', { open: true })), src).toBe(src);
    }
  });

  it('types: × binds tighter than +, which binds tighter than →', () => {
    expect(printType(parseType('Nat + Bool * Nat -> Unit', 'data'))).toBe('Nat + Bool × Nat → Unit');
    expect(printType(parseType('(Nat + Bool) * Nat', 'data'))).toBe('(Nat + Bool) × Nat');
    expect(printType(parseType('{a: Nat, b: Bool -> Bool}', 'data'))).toBe('{a: Nat, b: Bool → Bool}');
  });

  it('a top-level let ... in is an expression, not a definition', () => {
    const p = parseProgram('let x = 1 in let y = 2 in (x, y)', 'data');
    expect(p.defs.length).toBe(0);
    expect(print(ev('let x = 1 in let y = 2 in (x, y)').final)).toBe('(1, 2)');
  });

  it('evaluates pairs, sums, records, let and fix', () => {
    expect(print(ev('snd (fst ((1, true), unit))').final)).toBe('true');
    expect(print(ev('case inr true as Nat + Bool of inl n ⇒ n | inr b ⇒ if b then 7 else 8').final)).toBe('7');
    expect(print(ev('{a = pred 3, b = iszero 0}.a').final)).toBe('2');
    const plus = 'let plus = fix (\\p:Nat->Nat->Nat. \\m:Nat. \\n:Nat. if iszero m then n else succ (p (pred m) n))\n';
    expect(print(ev(plus + 'plus 3 4').final)).toBe('7');
    const r = ev('fix (\\x:Nat. x)');
    expect(r.outcome).toBe('diverged');
  });

  it('let and case are capture-avoiding binders', () => {
    const t = parseTerm('let y = x in (y, x)', 'data', { open: true });
    expect(freeVars(t)).toEqual(new Set(['x']));
    const s = subst(t, 'x', v('y'));
    expect(print(s)).toBe('let y₁ = y in (y₁, y)');
    const c = parseTerm('case s of inl a ⇒ (a, b) | inr b ⇒ b', 'data', { open: true });
    expect(freeVars(c)).toEqual(new Set(['s', 'b']));
    expect(print(subst(c, 'b', v('a')))).toBe('case s of inl a₁ ⇒ (a₁, a) | inr b ⇒ b');
  });

  it('type checks the new constructs, with errors', () => {
    const ty = (src: string) => { const t = typeOf(parseTerm(src, 'data')); return t && printType(t); };
    expect(ty('(1, true)')).toBe('Nat × Bool');
    expect(ty('\\s:Nat + Bool. case s of inl n ⇒ iszero n | inr b ⇒ b')).toBe('Nat + Bool → Bool');
    expect(ty('{x = 1, y = unit}.y')).toBe('Unit');
    expect(ty('let f = \\x:Nat. (x, x) in f 2')).toBe('Nat × Nat');
    expect(ty('fix (\\f:Nat->Nat. \\n:Nat. f n)')).toBe('Nat → Nat');
    const err = (src: string) => firstError(derive(parseTerm(src, 'data')))?.error;
    expect(err('fst 0')).toMatch(/needs a pair/);
    expect(err('inl true as Nat + Bool')).toMatch(/left side/);
    expect(err('inl 0 as Nat')).toMatch(/sum type/);
    expect(err('case inl 0 as Nat + Bool of inl x ⇒ x | inr y ⇒ y')).toMatch(/same type/);
    expect(err('{x = 1}.y')).toMatch(/no field y/);
    expect(err('fix (\\x:Nat. true)')).toMatch(/T → T/);
  });

  it('every data example parses, and its result is well typed and safe unless the example says otherwise', () => {
    for (const e of EXAMPLES.filter((e) => e.level === 'data')) {
      const p = parseProgram(e.source, 'data');
      const a = audit(p);
      expect(['ill-typed', 'safe', 'unknown'], e.id).toContain(a.verdict);
    }
  });
});

describe('type safety, with and without bugs', () => {
  // These two run thousands of seeded random programs: a fixed amount of work that takes
  // about 3–6 s, so on a slower machine they can pass vitest's default 5 s timeout.
  const SLOW = 60_000;

  it('random well-typed programs of the data level are safe', () => {
    const r = srng(7);
    let typed = 0;
    for (let i = 0; i < 3000; i++) {
      const t = randomProgram(r, { slip: 0.05 });
      if (!typeOf(t)) continue;
      typed++;
      const a = auditTerm(t, NO_BUGS, { maxSteps: 300, maxSize: 2000, maxWork: 50_000 });
      expect(['safe', 'unknown'], print(t) + ' ' + a.verdict).toContain(a.verdict);
    }
    expect(typed).toBeGreaterThan(1000);
  }, SLOW);

  it("each unsafe bug's counterexample goes wrong the way it says", () => {
    for (const b of BUGS.filter((b) => !b.safe)) {
      const t = parseTerm(b.counterexample!, 'data');
      const a = auditTerm(t, new Set([b.id]));
      expect(a.verdict, b.id).toBe(b.breaks);
      // and without the bug, the program is either rejected or fine
      expect(['ill-typed', 'safe'], b.id).toContain(auditTerm(t).verdict);
    }
  });

  it('random search finds a counterexample for every unsafe bug, and none for the safe ones', () => {
    for (const b of BUGS) {
      const res = search(new Set([b.id]), { seed: 3, tries: 3000 });
      expect(res.found !== null, `${b.id}: ${res.found && print(res.found)}`).toBe(!b.safe);
      if (res.found) expect(size(res.found), print(res.found)).toBeLessThan(12);
    }
  }, SLOW);
});

// ---------- chapter 5: normalization ----------

describe('normalization', () => {
  const prog = (id: string) => inlineDefs(parseProgram(exampleById(id)!.source, 'stlc'))!;

  it('lists every redex, including under λ, with its degree', () => {
    const t = parseTerm('\\x:Nat. (\\y:Nat. y) ((\\f:Nat->Nat. f) (\\z:Nat. z) x)', 'stlc');
    const rs = redexes(t);
    expect(rs.map((r) => [r.path.join(''), r.degree])).toEqual([['0', 2], ['010', 3]]);
    expect(typeDegree(parseType('(Nat -> Nat) -> Nat'))).toBe(3);
  });

  it("Turing's choice always decreases (degree, count), and reaches the normal form", () => {
    for (const id of ['nm-dup', 'nm-four', 'nm-tower', 'nm-growth']) {
      let t = prog(id), m = measure(t), steps = 0;
      for (;;) {
        const r = turingChoice(redexes(t));
        if (!r) break;
        t = contract(t, r);
        const m2 = measure(t);
        expect(measureLess(m2, m) || r.rule !== 'β', id).toBe(true);
        m = m2; steps++;
      }
      expect(steps, id).toBeGreaterThan(0);
    }
    // 2^(2^2) = 16
    let t = prog('nm-tower');
    for (let r = turingChoice(redexes(t)); r; r = turingChoice(redexes(t))) t = contract(t, r);
    expect(print(t).split('(').length - 1).toBe(15); // 16 applications: f (f (… (f x)))
  });

  it('every reduction order ends at the same normal form', () => {
    for (const id of ['nm-dup', 'nm-four', 'nm-growth']) {
      const e = explore(prog(id));
      expect(e.complete, id).toBe(true);
      expect(e.normalForms.length, id).toBe(1);
      expect(e.longest, id).toBeGreaterThanOrEqual(e.shortest);
    }
    const g = explore(prog('nm-growth'));
    expect(g.longest).toBeGreaterThan(g.shortest);
    // too many orders to explore fully, but all of those explored agree
    const c = explore(prog('nm-constants'), 2000);
    expect(c.complete).toBe(false);
    expect(c.normalForms.length).toBe(1);
  });

  it('printSegments nests marks', () => {
    const t = parseTerm('(\\x:Nat. x) ((\\y:Nat. y) 0)', 'stlc');
    const segs = printSegments(t, redexes(t).map((r) => r.path));
    expect(segs.length).toBe(1);
    const outer = segs[0] as { id: number; parts: unknown[] };
    expect(outer.id).toBe(0);
    expect(outer.parts.some((p) => typeof p === 'object')).toBe(true);
  });

  it('random well-typed STLC terms normalize under every strategy', () => {
    const r = rng(11);
    let typed = 0;
    for (let i = 0; i < 1500; i++) {
      const t = randomTerm(r, 5, []);
      if (!typeOf(t)) continue;
      typed++;
      for (const s of STRATEGIES) expect(run(t, s.id, new Map(), { maxSteps: 3000 }).outcome, print(t) + ' ' + s.id).not.toBe('diverged');
    }
    expect(typed).toBeGreaterThan(50);
  });
});

describe('the logic level and the prover', () => {
  const prop = (s: string) => parseType(s, 'logic');
  it('parses and type checks every logic example', () => {
    for (const e of EXAMPLES.filter((e) => e.level === 'logic')) {
      const prog = parseProgram(e.source, 'logic');
      const res = checkProgram(prog);
      expect(res.every((r) => r.type !== null), e.id).toBe(true);
    }
  });
  it('prints propositions in logic notation', () => {
    expect(printProp(prop('A * B -> ~(B + A)'))).toBe('A ∧ B → ¬(B ∨ A)');
    expect(printProp(prop('A /\\ True -> False'))).toBe('¬(A ∧ ⊤)');
  });
  it('normalizing a proof removes detours and keeps the proposition', () => {
    for (const id of ['lg-detour', 'lg-case-detour']) {
      let t = inlineDefs(parseProgram(exampleById(id)!.source, 'logic'))!;
      const T = typeOf(t)!;
      for (let i = 0; i < 100; i++) { const rs = redexes(t); if (!rs.length) break; t = contract(t, rs[0]); }
      expect(redexes(t).length).toBe(0);
      expect(typeEq(typeOf(t)!, T)).toBe(true);
    }
  });
  const provableOnes = ['A -> A', 'A -> B -> A', 'A * B -> B * A', 'A + B -> B + A', '(A -> B) -> (B -> C) -> A -> C',
    '(A * B -> C) -> A -> B -> C', '(A -> B) -> ~B -> ~A', 'A -> ~~A', '~~~A -> ~A', '(A + B -> C) -> (A -> C) * (B -> C)',
    'A * (B + C) -> A * B + A * C', '~(A + B) -> ~A * ~B', '~~(A + ~A)', '~A + ~B -> ~(A * B)', '((A -> B) -> A) -> ~~A'];
  const classicalOnly = ['A + ~A', '~~A -> A', '((A -> B) -> A) -> A', '~(A * B) -> ~A + ~B', '(A -> B) + (B -> A)'];
  it('decides intuitionistic provability (G4ip) and classical validity', () => {
    for (const s of provableOnes) { expect(provable([], prop(s)), s).toBe(true); expect(classicallyValid(prop(s)), s).toBe(true); }
    for (const s of classicalOnly) { expect(provable([], prop(s)), s).toBe(false); expect(classicallyValid(prop(s)), s).toBe(true); }
    for (const s of ['A', 'A -> B', '(A -> B) -> A']) { expect(provable([], prop(s)), s).toBe(false); expect(classicallyValid(prop(s)), s).toBe(false); }
  });
  it('proves automatically, and the proof term has the right type', () => {
    for (const s of provableOnes) {
      const P = prop(s);
      const root = newProof(P);
      expect(autoProve(root), s).toBe(true);
      expect(proofComplete(root)).toBe(true);
      const t = proofTerm(root);
      expect(typeEq(typeOf(t)!, P), `${s}: ${print(t)}`).toBe(true);
    }
    for (const s of classicalOnly) expect(autoProve(newProof(prop(s))), s).toBe(false);
  });
  it('builds proofs with holes, tactic by tactic', () => {
    const root = newProof(prop('A * B -> B * A'));
    expect(applyTactic(root, { kind: 'intro', name: 'p' })).toBe(true);
    const [g] = openGoals(root);
    expect(applyTactic(g, { kind: 'split' })).toBe(true);
    expect(print(proofTerm(root))).toBe('λp:A × B. (?1, ?2)');
    const opts = tacticsFor(openGoals(root)[0], namesIn(root));
    expect(opts.some((o) => o.tactic.kind === 'destruct')).toBe(true);
    expect(hintFor(openGoals(root)[0], namesIn(root))).not.toBeNull();
  });
});

describe('control: callcc and CPS', () => {
  const runEx = (id: string) => run(inlineDefs(parseProgram(exampleById(id)!.source, 'control'))!, 'cbv');
  it('type checks every control example', () => {
    for (const e of EXAMPLES.filter((e) => e.level === 'control')) {
      expect(checkProgram(parseProgram(e.source, 'control')).every((r) => r.type !== null), e.id).toBe(true);
    }
  });
  it('callcc gives callcc the type of Peirce\'s law', () => {
    const t = parseTerm('\\f:(A -> B) -> A. callcc f', 'control');
    expect(printProp(typeOf(t)!)).toBe('((A → B) → A) → A');
    expect(typeOf(parseTerm('callcc (\\k:Nat -> Bool. true)', 'control'))).toBeNull();
  });
  it('captures and discards the context', () => {
    expect(print(runEx('cc-basic').final)).toBe('6');
    expect(print(runEx('cc-unused').final)).toBe('7');
    expect(print(runEx('cc-exit').final)).toBe('100');
    expect(print(runEx('cc-lem').final)).toBe('42');
    expect(print(runEx('cc-dne').final)).toBe('42');
    const r = runEx('cc-basic');
    expect(r.steps.map((s) => s.rules[s.rules.length - 1])).toContain('E-CallCC');
    expect(r.steps.map((s) => s.rules[s.rules.length - 1])).toContain('E-Abort');
  });
  it('preserves types along a run, through captured continuations', () => {
    for (const id of ['cc-basic', 'cc-exit', 'cc-lem', 'cc-dne']) {
      const t0 = inlineDefs(parseProgram(exampleById(id)!.source, 'control'))!;
      const T = typeOf(t0)!;
      for (const s of run(t0, 'cbv').steps) expect(typeEq(typeOf(s.after)!, T), `${id}: ${print(s.after)}`).toBe(true);
    }
  });
  it('the CPS translation has type (⟦T⟧ → R) → R and computes the same value', () => {
    for (const id of ['cc-basic', 'cc-unused', 'cc-lem', 'cc-dne', 'cc-peirce', 'data-pairs', 'data-sums', 'lg-or']) {
      const e = exampleById(id)!;
      const t = inlineDefs(parseProgram(e.source, e.level))!;
      const c = cps(t);
      const R: Type = { tag: 'Var', name: c.answer };
      expect(typeEq(typeOf(c.term)!, arrow(arrow(c.target, R), R)), `${id}: ${print(c.term)}`).toBe(true);
      expect(print(c.term)).not.toContain('callcc');
      if (runnable(c)) expect(print(run(withIdentity(c), 'cbv').final), id).toBe(print(run(t, 'cbv').final));
    }
  });
  it('reading R as ⊥ gives the double negation translation', () => {
    const c = cps(parseTerm('\\f:(A -> B) -> A. callcc f', 'control'));
    const T = substType(arrow(arrow(c.target, { tag: 'Var', name: c.answer }), { tag: 'Var', name: c.answer }), c.answer, Empty);
    expect(printProp(T)).toBe('¬¬(((A → ¬¬B) → ¬¬A) → ¬¬A)');
  });
  it('proves classical tautologies with RAA, and the proofs are well-typed programs', () => {
    for (const s of ['A + ~A', '~~A -> A', '((A -> B) -> A) -> A', '~(A * B) -> ~A + ~B', '(A -> B) + (B -> A)', 'A -> A']) {
      const P = parseType(s, 'logic');
      const root = newProof(P);
      expect(autoProve(root, undefined, 0, true), s).toBe(true);
      const t = proofTerm(root);
      expect(typeEq(typeOf(t)!, P), `${s}: ${print(t)}`).toBe(true);
    }
    expect(autoProve(newProof(parseType('A -> B', 'logic')), undefined, 0, true)).toBe(false);
  });
});

describe('type inference (chapter 8)', () => {
  const schemeOf = (src: string) => {
    const items = inferProgram(parseProgram(src, 'ml'));
    const last = items[items.length - 1];
    return last.scheme ? printScheme(last.scheme) : `error: ${firstError(last.derivation)?.error}`;
  };

  it('parses the ml level: no annotations, inl without as, type variables', () => {
    expect(print(parseTerm('\\f x. f (f x)', 'ml'))).toBe('λf x. f (f x)');
    expect(print(parseTerm('inl 0', 'ml'))).toBe('inl 0');
    const t = parseTerm("\\x:'a -> 'b. x", 'ml');
    expect(t.tag === 'Lam' && t.ann && printType(t.ann)).toBe("'a → 'b");
    expect(tryParse('{x = 1}', 'ml').ok).toBe(false);
    expect(tryParse('let x = 1 in x', 'ml').ok).toBe(true);
  });

  it('names type variables α, β, …', () => {
    expect([0, 1, 2, 20, 21].map(greek)).toEqual(['α', 'β', 'γ', 'α₁', 'β₁']);
  });

  it('infers principal types', () => {
    const cases: [string, string][] = [
      ['\\x. x', '∀α. α → α'],
      ['\\f x. f (f x)', '∀α. (α → α) → α → α'],
      ['\\f g x. f (g x)', '∀α β γ. (α → β) → (γ → α) → γ → β'],
      ['\\x y. x', '∀α β. α → β → α'],
      ['\\p. (snd p, fst p)', '∀α β. α × β → β × α'],
      ['\\x y. if iszero x then y else succ y', 'Nat → Nat → Nat'],
      ['\\s. case s of inl n => succ n | inr b => if b then 1 else 0', 'Nat + Bool → Nat'],
      ['\\x. inl x', '∀α β. α → α + β'],
      ['fix (\\f n. if iszero n then 0 else f (pred n))', 'Nat → Nat'],
      ["\\(x y: 'a). if true then x else y", '∀α. α → α → α'],
      ["\\(x: 'a). succ x", 'Nat → Nat'],
      ['let id = \\x. x in (id 1, id true)', 'Nat × Bool'],
      ['\\y. let f = \\x. y in (f 1, f true)', '∀α. α → α × α'],
    ];
    for (const [src, want] of cases) expect(schemeOf(src), src).toBe(want);
  });

  it('reports errors: occurs check, clashes, and λ-bound variables are monomorphic', () => {
    expect(schemeOf('\\x. x x')).toContain('infinite type');
    expect(schemeOf('\\x. if x then 0 else x')).toContain('the two branches must have the same type');
    expect(schemeOf('(\\id. (id 1, id true)) (\\x. x)')).toContain('expects an argument of type Nat, but the argument has type Bool');
    expect(schemeOf('\\f. (f 1, f true)')).toContain('error');
    expect(schemeOf('succ true')).toContain('must be Nat');
    expect(schemeOf('1 2')).toContain('not a function');
  });

  it('definitions are generalized and instantiated at each use', () => {
    const items = inferProgram(parseProgram(exampleById('ml-defs')!.source, 'ml'));
    expect(items.map((it) => it.scheme && printScheme(it.scheme))).toEqual(['∀α. α → α', '∀α β γ. (α → β) → (γ → α) → γ → β', '∀α β. α × β → β × α', 'Nat × Bool']);
    const v = firstError(items[3].derivation);
    expect(v).toBeNull();
    const side = (d: typeof items[0]['derivation']): string[] => [...(d.side ? [d.side] : []), ...d.premises.flatMap(side)];
    expect(side(items[3].derivation)).toContain('id : ∀α. α → α, with α := Nat');
  });

  it('every ml example parses, and the well-typed ones run to a value', () => {
    for (const e of EXAMPLES.filter((e) => e.level === 'ml')) {
      const p = parseProgram(e.source, 'ml');
      const items = inferProgram(p);
      if (!items.every((it) => it.type) || !p.main) continue;
      const r = run(p.main.term, 'cbv', new Map(p.defs.map((d) => [d.name, d.term])));
      expect(['value'], e.id).toContain(r.outcome);
    }
  });

  it('preservation: after each step, the original type is an instance of the new principal type', () => {
    for (const id of ['ml-defs', 'ml-lemma', 'ml-plus', 'ml-let', 'ml-sum']) {
      const p = parseProgram(exampleById(id)!.source, 'ml');
      const items = inferProgram(p), globals = globalSchemes(items);
      const T = items[items.length - 1].type!;
      const main = id === 'ml-sum' ? app(p.main!.term, parseTerm('inr true', 'ml')) : p.main!.term;
      const T0 = id === 'ml-sum' ? Nat : T;
      for (const s of run(main, 'cbv', new Map(p.defs.map((d) => [d.name, d.term]))).steps) {
        const r = inferTerm(s.after, globals);
        expect(r.scheme && isInstance(r.scheme, T0), `${id}: ${print(s.after)}`).toBe(true);
      }
    }
  });

  it('unification: the two-phase method finds the same principal type as algorithm W', () => {
    const srcs = ['\\f x. f (f x)', '\\f g x. f (g x)', '\\p. (snd p, fst p)', '\\x y. if iszero x then y else succ y',
      '\\s. case s of inl n => succ n | inr b => if b then 1 else 0', 'fix (\\f n. if iszero n then 0 else succ (f (pred n)))',
      '\\f. f (f 1)', '\\x. inr x', '\\f x. (f x, f (f x))', "\\(x: 'a) (y: 'b). (y, x)"];
    for (const src of srcs) {
      const t = parseTerm(src, 'ml');
      const c = generate(t), s = solve(c.constraints);
      expect(s.ok, src).toBe(true);
      const T = solvedType(c, s)!;
      expect(printScheme(canonicalScheme({ vars: ftv(T), type: T })), src).toBe(printScheme(inferTerm(t).scheme!));
    }
  });

  it('unification steps: occurs check, clash, and the rules used', () => {
    const self = solve(generate(parseTerm('\\x. x x', 'ml')).constraints);
    expect(self.ok).toBe(false);
    expect(self.steps.map((s) => s.rule)).toEqual(['Occurs']);
    const twice = solve(generate(parseTerm('\\f x. f (f x)', 'ml')).constraints);
    expect(twice.steps.map((s) => s.rule)).toEqual(['Eliminate', 'Decompose', 'Eliminate', 'Eliminate']);
    const clash = solve(generate(parseTerm('\\x. if x then 0 else x', 'ml')).constraints);
    expect(clash.steps.at(-1)!.rule).toBe('Clash');
    const mono = generate(parseTerm('let id = \\x. x in (id 1, id true)', 'ml'));
    expect(mono.hasLet).toBe(true);
    expect(solve(mono.constraints).ok).toBe(false);
  });

  it('let-polymorphism can make types exponentially large', () => {
    const items = inferProgram(parseProgram(exampleById('ml-explode')!.source, 'ml'));
    const count = (s: string) => s.split('α').length - 1;
    expect(items.map((it) => count(printType(it.type!)))).toEqual([3, 5, 17, 17]);
  });
});

describe('System F (chapter 9)', () => {
  const F = { closedTypes: true };
  const typeIn = (src: string) => {
    const p = parseProgram(src, 'systemf');
    const items = checkProgram(p, undefined, F);
    const last = items[items.length - 1];
    return last.type ? printType(foldAliases(last.type, p.types ?? [])) : `error: ${firstError(last.derivation)?.error}`;
  };
  const value = (src: string) => {
    const p = parseProgram(src, 'systemf');
    return print(run(p.main!.term, 'cbv', new Map(p.defs.map((d) => [d.name, d.term])), { maxSteps: 20000 }).final);
  };

  it('parses Λ, type application, ∀ and type abbreviations, and prints them back', () => {
    const t = parseTerm('/\\X Y. \\f:forall Z. Z -> X. f [Y]', 'systemf');
    expect(print(t)).toBe('ΛX Y. λf:∀Z. Z → X. f [Y]');
    expect(print(t, { ascii: true })).toBe('/\\X Y. \\f:forall Z. Z -> X. f [Y]');
    expect(printType(parseType('(forall X. X) -> forall Y. Y * Y', 'systemf'))).toBe('(∀X. X) → ∀Y. Y × Y');
    const p = parseProgram('type T = forall X. X -> X\nlet id = /\\X. \\x:X. x\nid [T] id', 'systemf');
    expect(p.types?.map((a) => a.name)).toEqual(['T']);
    expect(tryParse('type T = X -> X', 'systemf').ok).toBe(false);
  });

  it('types are equal up to the names of bound variables', () => {
    expect(typeEq(parseType('forall X. X -> X', 'systemf'), parseType('forall Y. Y -> Y', 'systemf'))).toBe(true);
    expect(typeEq(parseType('forall X Y. X -> Y', 'systemf'), parseType('forall Y X. X -> Y', 'systemf'))).toBe(false);
  });

  it('substitution of types avoids capture', () => {
    const T = parseType('forall Y. X -> Y', 'systemf');
    expect(printType(substTy(T, 'X', tvar('Y')))).toBe('∀Y₁. Y → Y₁');
    const t = parseTerm('/\\Y. \\x:X. x', 'systemf', { open: true });
    expect(print(substTyInTerm(t, 'X', tvar('Y')))).toBe('ΛY₁. λx:Y. x');
  });

  it('T-TAbs and T-TApp', () => {
    expect(typeIn('/\\X. \\x:X. x')).toBe('∀X. X → X');
    expect(typeIn('(/\\X. \\x:X. x) [Nat]')).toBe('Nat → Nat');
    expect(typeIn('/\\X. \\x:X. /\\X. x')).toBe('∀X. X → ∀X₁. X');
    expect(typeIn('\\x:X. x')).toContain('not in scope');
    expect(typeIn('(\\x:Nat. x) [Nat]')).toContain('not polymorphic');
    expect(typeIn('(/\\X. \\x:X. x) 3')).toContain('apply it to a type first');
  });

  it('every System F example has the expected type and value', () => {
    const want: Record<string, [string, string]> = {
      'sf-id': ['Nat × Bool', '(3, true)'],
      'sf-rank2': ['Nat × Bool', '(1, true)'],
      'sf-twice': ['Nat × Bool', '(2, true)'],
      'sf-bool': ['Bool', 'true'],
      'sf-nat': ['Nat', '8'],
      'sf-pred': ['Nat', '2'],
      'sf-list': ['Nat × Nat', '(3, 42)'],
      'sf-self': ['∀X. X → X', 'ΛX. λx:X. x'],
      'sf-ack': ['Nat', '7'],
      'sf-logic-id': ['∀A. A → A', 'ΛA. λa:A. a'],
      'sf-logic-bot': ['∀A. False → A', 'ΛA. λe:∀X. X. e [A]'],
    };
    for (const e of EXAMPLES.filter((e) => e.level === 'systemf' && e.id.startsWith('sf-'))) {
      if (e.id === 'sf-wrong') { expect(typeIn(e.source)).toContain('error'); continue; }
      expect(typeIn(e.source), e.id).not.toContain('error');
      if (want[e.id]) {
        expect(typeIn(e.source), e.id).toBe(want[e.id][0]);
        expect(value(e.source), e.id).toBe(want[e.id][1]);
      }
    }
  });

  it('type erasure: the erased program computes the erased result, without the E-TAppTAbs steps', () => {
    for (const id of ['sf-id', 'sf-rank2', 'sf-twice', 'sf-bool', 'sf-nat', 'sf-pred', 'sf-list', 'sf-ack']) {
      const p = parseProgram(exampleById(id)!.source, 'systemf');
      const typed = run(p.main!.term, 'cbv', new Map(p.defs.map((d) => [d.name, d.term])), { maxSteps: 20000 });
      const erased = run(erase(p.main!.term), 'cbv', new Map(p.defs.map((d) => [d.name, erase(d.term)])), { maxSteps: 20000 });
      expect(print(erased.final), id).toBe(print(erase(typed.final)));
      const tsteps = typed.steps.filter((s) => s.rules.at(-1) === 'E-TAppTAbs').length;
      expect(erased.steps.length, id).toBe(typed.steps.length - tsteps);
    }
  });

  it('preservation: every step of a run keeps the type', () => {
    for (const id of ['sf-nat', 'sf-bool', 'sf-list', 'sf-self', 'sf-rank2', 'sf-pred']) {
      const p = parseProgram(exampleById(id)!.source, 'systemf');
      const items = checkProgram(p, undefined, F);
      const globals = new Map(items.filter((it) => it.name).map((it) => [it.name!, it.type]));
      const T = items[items.length - 1].type!;
      for (const s of run(p.main!.term, 'cbv', new Map(p.defs.map((d) => [d.name, d.term])), { maxSteps: 20000 }).steps) {
        expect(typeEq(typeOf(s.after, [], globals, undefined, F)!, T), `${id}: ${print(s.after)}`).toBe(true);
      }
    }
  });
});

describe('chapter 10: parametricity', () => {
  const F = { closedTypes: true };
  const T = (s: string) => parseType(s, 'systemf');
  const prog = (src: string) => {
    const p = parseProgram(src, 'systemf');
    return { p, defs: new Map(p.defs.map((d) => [d.name, d.term])), items: checkProgram(p, undefined, F) };
  };

  it('eq compares values of any type, and is typed ∀X. X → X → Bool', () => {
    const { p, defs, items } = prog('let pick = /\\X. \\x:X. \\y:X. \\z:X. if eq [X] x y then z else x\npick [Nat] 2 2 7');
    expect(printType(items[0].type!)).toBe('∀X. X → X → X → X');
    expect(print(run(p.main!.term, 'cbv', defs).final)).toBe('7');
    expect(print(evaluate(parseTerm('eq [Nat * Bool] (1, true) (1, false)', 'systemf')))).toBe('false');
    const partial = run(parseTerm('eq [Nat] 1', 'systemf'), 'cbv');
    expect(partial.outcome).toBe('value');
    // the erased program runs too
    expect(print(run(erase(p.main!.term), 'cbv', new Map([...defs].map(([x, t]) => [x, erase(t)]))).final)).toBe('7');
  });

  it('free theorems: functions as relations', () => {
    expect(printFormula(freeTheorem('f', T('forall X. X -> X'))!)).toBe('for all types A, B and every function h : A → B,\nfor all x : A,\n    h (f x) = f (h x)');
    expect(formulaInline(freeTheorem('f', T('forall X. X -> Nat'))!)).toBe('for all types A, B and every function h : A → B, for all x : A, f x = f (h x)');
    // a contravariant argument: the function is composed with h
    expect(formulaInline(freeTheorem('f', T('forall X. (X -> Bool) -> X -> Bool'))!)).toBe('for all types A, B and every function h : A → B, for all p : B → Bool and x : A, f (λa. p (h a)) x = f p (h x)');
    // an argument of mixed variance: a hypothesis
    const twice = freeTheorem('n', T('forall X. (X -> X) -> X -> X'))!;
    expect(formulaInline(twice)).toBe('for all types A, B and every function h : A → B, for all p : A → A and q : B → B, if for all x : A, h (p x) = q (h x) then for all y : A, h (n p y) = n q (h y)');
    // a ∀ inside: an arbitrary relation
    expect(formulaInline(freeTheorem('f', T('forall X. (forall Y. Y -> X) -> X'))!)).toContain('every relation S between C and D');
    expect(freeTheorem('f', T('Nat -> Nat'))).toBeNull();
  });

  it('every chapter 10 example is well typed', () => {
    for (const e of EXAMPLES.filter((e) => e.id.startsWith('pr-'))) {
      for (const it of prog(e.source).items) expect(it.type, `${e.id}: ${it.name}`).not.toBeNull();
    }
  });

  it('free theorems hold for System F programs, and fail with eq', () => {
    for (const id of ['pr-id', 'pr-swap', 'pr-const', 'pr-test', 'pr-mine', 'pr-eq-swap', 'pr-eq-choose']) {
      const { defs, items } = prog(exampleById(id)!.source);
      for (const it of items.filter((it) => it.name && it.type?.tag === 'Forall')) {
        expect(testTheorem(freeTheorem(it.name!, it.type!, defs.keys())!, defs).status, `${id}: ${it.name}`).toBe('ok');
      }
    }
    const { defs, items } = prog(exampleById('pr-eq')!.source);
    const r = testTheorem(freeTheorem('pick', items[0].type!)!, defs);
    expect(r.status).toBe('fail');
    const { items: tw } = prog(exampleById('pr-twice')!.source);
    expect(testTheorem(freeTheorem('twice', tw[0].type!)!, new Map()).status).toBe('untestable');
  });

  it('inhabitants: every term of a type, up to βη', () => {
    const show = (s: string) => {
      const r = inhabitants(T(s));
      return [r.terms.map((t) => print(t)), r.complete, r.infinite];
    };
    expect(show('forall X. X -> X')).toEqual([['ΛX. λx:X. x'], true, false]);
    expect(show('forall X. X -> X -> X')).toEqual([['ΛX. λx:X. λy:X. x', 'ΛX. λx:X. λy:X. y'], true, false]);
    expect(show('forall X Y. X * Y -> Y * X')).toEqual([['ΛX Y. λp:X × Y. (snd p, fst p)'], true, false]);
    expect(show('forall X Y. X -> Y')).toEqual([[], true, false]);
    expect(show('forall X. (X -> X) -> X')).toEqual([[], true, false]);
    const n = inhabitants(T('forall X. (X -> X) -> X -> X'), 5);
    expect(n.infinite).toBe(true);
    expect(n.terms.map((t) => print(erase(t)))).toEqual(['λf x. x', 'λf x. f x', 'λf x. f (f x)', 'λf x. f (f (f x))', 'λf x. f (f (f (f x)))']);
    expect(inhabitants(T('forall X. X -> Nat')).error).toContain('Nat');
    expect(inhabitants(T('forall X. X * X -> X * X')).terms.length).toBe(4);
  });

  it('matches a definition with the inhabitant it normalizes to', () => {
    const { defs } = prog(exampleById('pr-mine')!.source);
    const cands = inhabitants(T('forall X. X -> X -> X')).terms;
    expect(['first', 'tricky', 'test'].map((x) => whichInhabitant(defs.get(x)!, cands, defs))).toEqual([0, 1, 1]);
    const { defs: d2 } = prog(exampleById('pr-eq-choose')!.source);
    expect(whichInhabitant(d2.get('same')!, cands, d2)).toBe(-1); // stuck on eq of two variables
    expect(print(normalForm(parseTerm('(\\p:Nat * Nat. fst p) (1, 2)', 'systemf'), new Map())!)).toBe('1');
    expect(print(etaReduce(parseTerm('\\x:Nat. f x', 'systemf', { open: true })))).toBe('f');
  });
});

describe('chapter 11: existential types', () => {
  const F = { closedTypes: true };
  const T = (s: string) => parseType(s, 'systemf');
  const prog = (src: string) => {
    const p = parseProgram(src, 'systemf');
    return { p, defs: new Map(p.defs.map((d) => [d.name, d.term])), items: checkProgram(p, undefined, F) };
  };
  const typeIn = (src: string) => {
    const { p, items } = prog(src);
    const last = items[items.length - 1];
    return last.type ? printType(foldAliases(last.type, p.types ?? [])) : `error: ${firstError(last.derivation)?.error}`;
  };
  const COUNTER = 'type Counter = exists X. {new: X, inc: X -> X, get: X -> Nat}\nlet counter = {*Nat, {new = 0, inc = \\n:Nat. succ n, get = \\n:Nat. n}} as Counter\n';

  it('parses ∃ types, packages, unpacking and records, and prints them back', () => {
    expect(printType(T('exists X Y. X * Y'))).toBe('∃X Y. X × Y');
    expect(printType(T('∃X. {a: X, b: X -> Nat}'), true)).toBe('exists X. {a: X, b: X -> Nat}');
    const t = parseTerm('let {X, p} = {*Nat, (0, \\n:Nat. n)} as exists X. X * (X -> Nat) in (snd p) (fst p)', 'systemf');
    expect(print(t)).toBe('let {X, p} = {*Nat, (0, λn:Nat. n)} as ∃X. X × (X → Nat) in snd p (fst p)');
    expect(print(parseTerm(print(t, { ascii: true }), 'systemf'))).toBe(print(t));
    // a package as the last argument extends to the right; records and projections
    expect(print(parseTerm('f {*Nat, 0} as exists X. X', 'systemf', { open: true }))).toBe('f ({*Nat, 0} as ∃X. X)');
    expect(print(parseTerm('{a = 1, b = true}.b', 'systemf'))).toBe('{a = 1, b = true}.b');
  });

  it('T-Pack and T-Unpack, and abstract types that escape', () => {
    expect(typeIn(COUNTER + 'counter')).toBe('Counter');
    expect(typeIn(COUNTER + 'let {C, c} = counter in c.get (c.inc c.new)')).toBe('Nat');
    expect(typeIn(COUNTER + 'let {C, c} = counter in c.get (succ c.new)')).toContain('has type C, but must be Nat');
    expect(typeIn(COUNTER + 'let {C, c} = counter in c.new')).toContain("can't escape");
    expect(typeIn('{*Nat, true} as exists X. X')).toContain('must have type Nat');
    expect(typeIn('{*Nat, 0} as Nat')).toContain('not one');
    expect(typeIn('let {X, x} = 0 in x')).toContain('existential type');
    expect(typeIn('{*Y, 0} as exists X. Nat')).toContain('not in scope');
    // the same witness can be packed at different types
    expect(typeIn('{*Nat, 0} as exists X. X')).toBe('∃X. X');
    expect(typeIn('{*Nat, 0} as exists X. Nat')).toBe('∃X. Nat');
    // opening a package inside a Λ that binds the same name renames the abstract type
    expect(typeIn('/\\X. \\x:X. let {X, y} = {*Nat, 0} as exists X. X in x')).toBe('∀X. X → X');
    expect(derive(parseTerm('{*Nat, 0} as exists X. X', 'systemf'), [], new Map(), undefined, F).rule).toBe('T-Pack');
  });

  it('evaluates E-UnpackPack, substituting the witness type', () => {
    const { p, defs } = prog(COUNTER + 'let {C, c} = counter in c.get (c.inc (c.inc c.new))');
    const r = run(p.main!.term, 'cbv', defs);
    expect(r.outcome).toBe('value');
    expect(print(r.final)).toBe('2');
    expect(r.steps.map((s) => s.rules[s.rules.length - 1])).toContain('E-UnpackPack');
    const s = step(parseTerm('let {X, f} = {*Nat, \\x:Nat. x} as exists X. X -> X in /\\Y. \\y:X. y', 'systemf'), 'cbv')!;
    expect(print(s.after)).toBe('ΛY. λy:Nat. y');
    expect(print(erase(parseTerm('let {X, x} = {*Nat, 0} as exists X. X in x', 'systemf')))).toBe('let x = 0 in x');
  });

  it('encodes ∃ with ∀, and the encoding type-checks and runs', () => {
    expect(printType(encodeType(T('exists X. X * (X -> Nat)')))).toBe('∀R. (∀X. X × (X → Nat) → R) → R');
    expect(printType(encodeType(T('forall R. exists X. X -> R')))).toBe('∀R R₁. (∀X. (X → R) → R₁) → R₁');
    for (const e of EXAMPLES.filter((e) => e.id.startsWith('ex-') && e.id !== 'ex-hide')) {
      const { p, defs } = prog(e.source);
      const enc = encodeProgram(p);
      for (const it of enc.items) {
        expect(it.checkedType && typeEq(it.checkedType, it.encodedType), `${e.id} ${it.name}`).toBe(true);
        expect(hasExists(it.checkedType!)).toBe(false);
      }
      if (p.main && !hasExists(enc.items[enc.items.length - 1].type)) {
        const encDefs = new Map(enc.program.defs.map((d) => [d.name, d.term]));
        const a = run(p.main.term, 'cbv', defs, { maxSteps: 20000 }), b = run(enc.program.main!.term, 'cbv', encDefs, { maxSteps: 20000 });
        expect(print(b.final), e.id).toBe(print(a.final));
      }
    }
    // the encoding needs the program's types
    expect(() => encodeProgram(prog('let x = succ true\nx').p)).toThrow();
  });

  it('observes packages with random clients', () => {
    expect(signature(T('exists X. {new: X, inc: X -> X, get: X -> Nat, f: (X -> X) -> X}'))).toEqual({
      ops: [{ label: 'new', args: [], result: 'X' }, { label: 'inc', args: ['X'], result: 'X' }, { label: 'get', args: ['X'], result: 'Nat' }], skipped: ['f'],
    });
    expect('error' in signature(T('exists X. X * X'))).toBe(true);
    const result = (id: string) => {
      const { defs, items } = prog(exampleById(id)!.source);
      const g = packageGroups(items)[0];
      return observe(g.names, g.type, defs);
    };
    const two = result('ex-two');
    expect(two.status).toBe('agree');
    const capped = result('ex-capped');
    expect(capped.status).toBe('differ');
    if (capped.status === 'differ') {
      expect(print(capped.client)).toBe('m.get (m.inc (m.inc (m.inc (m.inc m.new))))');
      expect(capped.results.map((r) => r.value)).toEqual(['4', '3']);
    }
    const sets = result('ex-sets');
    expect(sets.status).toBe('differ');
    if (sets.status === 'differ') expect(sets.results.map((r) => r.value)).toEqual(['true', 'true', 'false']);
    const { defs, items } = prog(exampleById('ex-sets')!.source);
    expect(observe(['fnset', 'listset'], packageGroups(items)[0].type, defs).status).toBe('agree');
  });

  it('runs the examples', () => {
    const expected: Record<string, [string, string]> = {
      'ex-counter': ['Nat', '2'],
      'ex-hide': ['Nat', '1'],
      'ex-objects': ['Nat × Nat', '(3, 1)'],
      'ex-encode': ['Nat', '2'],
      'ex-closure': ['Nat × Nat', '(6, 7)'],
    };
    for (const e of EXAMPLES.filter((e) => e.id.startsWith('ex-'))) {
      const { p, defs, items } = prog(e.source);
      const bad = items.filter((it) => !it.type).map((it) => it.name);
      expect(bad, e.id).toEqual(e.id === 'ex-hide' ? ['cheat', 'leak'] : []);
      if (!expected[e.id]) { expect(p.main, e.id).toBe(null); continue; }
      expect(typeIn(e.source), e.id).toBe(expected[e.id][0]);
      expect(print(run(p.main!.term, 'cbv', defs, { maxSteps: 20000 }).final), e.id).toBe(expected[e.id][1]);
    }
  });
});

describe('chapter 12: type operators and kinds', () => {
  const T = (s: string) => parseType(s, 'fomega');
  const prog = (src: string) => {
    const p = parseProgram(src, 'fomega');
    const tds = checkTypeDefs(p);
    const items = checkProgram(p, undefined, { closedTypes: true, typeDefs: defsMap(tds) });
    return { p, tds, items, defs: new Map(p.defs.map((d) => [d.name, d.term])) };
  };
  const kindOf = (src: string) => {
    const { tds } = prog(src);
    const d = tds[tds.length - 1];
    return d.kind ? printKind(d.kind) : `error: ${firstKindError(d.derivation)?.error}`;
  };
  const typeIn = (src: string) => {
    const { tds, items } = prog(src);
    const last = items[items.length - 1];
    return last.type ? printType(foldDefs(last.type, tds)) : `error: ${firstError(last.derivation)?.error}`;
  };

  it('parses kinds, type operators and their applications, and prints them back', () => {
    expect(printType(T('\\A B. A -> B'))).toBe('λA B. A → B');
    expect(printType(T('\\(F :: * -> *) A. F (F A)'))).toBe('λ(F :: * ⇒ *) A. F (F A)');
    expect(printType(T('\\F G :: * => *. F'))).toBe('λ(F :: * ⇒ *) (G :: * ⇒ *). F');
    expect(printType(T('forall F :: (* -> *) -> *. F (\\A. A * A)'))).toBe('∀F :: (* ⇒ *) ⇒ *. F (λA. A × A)');
    expect(printType(T('F A * G (B -> C) -> F A B'))).toBe('F A × G (B → C) → F A B');
    for (const src of ['\\(F :: * -> *) A. F (F A)', 'forall F :: (* -> *) -> *. F (\\A. A * A)', 'exists (S :: * -> *) A. S A', '(\\A. A) Nat']) {
      expect(printType(T(printType(T(src), true)))).toBe(printType(T(src)));
    }
    const t = parseTerm('/\\(F :: * -> *) A. \\x:F A. x', 'fomega');
    expect(print(t)).toBe('Λ(F :: * ⇒ *) A. λx:F A. x');
    expect(print(parseTerm(print(t, { ascii: true }), 'fomega'))).toBe(print(t));
    // type definitions with parameters are type operators, and stay names in the program
    const { p } = prog('type Pair A B = forall R. (A -> B -> R) -> R\nlet f = \\p:Pair Nat Bool. p');
    expect(printType(p.types![0].type)).toBe('λA B. ∀R. (A → B → R) → R');
    expect(print(p.defs[0].term)).toBe('λp:Pair Nat Bool. p');
    expect(tryParse('type P A = A', 'systemf').ok).toBe(false);
    // a bound variable hides a definition of the same name
    expect(print(prog('type A = Nat\nlet f = /\\A. \\x:A. x').p.defs[0].term)).toBe('ΛA. λx:A. x');
  });

  it('kinding: the STLC one level up', () => {
    expect(kindOf('type T = \\F :: * -> *. F Nat')).toBe('(* ⇒ *) ⇒ *');
    expect(kindOf('type T = \\A. \\F :: * -> *. F A')).toBe('* ⇒ (* ⇒ *) ⇒ *');
    expect(kindOf('type T = \\(F G :: * -> *) A. F (G A)')).toBe('(* ⇒ *) ⇒ (* ⇒ *) ⇒ * ⇒ *');
    expect(kindOf('type T = \\F :: (* -> *) -> *. F (\\A. A * A)')).toBe('((* ⇒ *) ⇒ *) ⇒ *');
    expect(kindOf('type P A B = A * B\ntype T = P Nat')).toBe('* ⇒ *');
    expect(kindOf('type T = Nat Bool')).toContain("can't be applied");
    expect(kindOf('type L A = A\ntype T = L L')).toContain('expects a type of kind *, but L has kind * ⇒ *');
    expect(kindOf('type T = \\A. A A')).toContain("can't be applied");
    expect(kindOf('type T = \\X :: * -> *. X X')).toContain('X expects a type of kind *');
    expect(kindOf('type T = (\\X. X X) (\\X. X X)')).toContain('error');
    expect(kindOf('type T = X')).toContain('not in scope');
    expect(kindOf('type L A = A\ntype T = L -> Nat')).toContain('each side of → must be a type of kind *');
    expect(kindOf('type T = forall F :: * -> *. F')).toContain('the body of ∀');
    const d = kinding(T('\\(F :: * -> *) A. F A'));
    expect(d.rule).toBe('K-Abs');
    expect(d.premises[0].premises[0].rule).toBe('K-App');
  });

  it('decides type equivalence by normalizing', () => {
    const DEFS = 'type Pair A B = forall R. (A -> B -> R) -> R\ntype Twice (F :: * -> *) A = F (F A)\ntype Square A = A * A';
    const { tds } = prog(DEFS);
    const defs = defsMap(tds);
    // a type that can use the definitions
    const T = (s: string) => parseProgram(`${DEFS}\ntype Q = ${s}`, 'fomega').types!.at(-1)!.type;
    expect(printType(normalize(T('Pair Nat Bool'), defs))).toBe('∀R. (Nat → Bool → R) → R');
    expect(equiv(T('Pair Nat Bool'), T('forall S. (Nat -> Bool -> S) -> S'), defs)).toBe(true);
    expect(equiv(T('Pair Nat Bool'), T('Pair Bool Nat'), defs)).toBe(false);
    expect(printType(normalize(T('Twice Square Nat'), defs))).toBe('(Nat × Nat) × Nat × Nat');
    expect(whnf(T('Twice Square Nat'), defs).tag).toBe('Prod');
    // β without δ: definitions stay folded
    expect(printType(betaNormal(T('(\\(F :: * -> *). F (F Nat)) Square')))).toBe('Square (Square Nat)');
    // capture-avoiding: (λA. ∀B. A → B) B is ∀B₁. B → B₁
    expect(printType(betaNormal(T('(\\A. forall B. A -> B) B')))).toBe('∀B₁. B → B₁');
    // step by step: δ, then β, leftmost-outermost
    const r = typeSteps(T('Twice Square Nat'), defs);
    expect(r.steps.map((s) => s.rule).join('')).toBe('δββδβδβδβ');
    expect(printType(r.normal)).toBe('(Nat × Nat) × Nat × Nat');
    const m = printTypeMarked(r.steps[1].type, r.steps[1].path);
    expect(m.text.slice(m.start, m.end)).toBe('(λ(F :: * ⇒ *) A. F (F A)) Square');
  });

  it('type checks with kinds and type equivalence', () => {
    const PAIR = 'type Pair A B = forall R. (A -> B -> R) -> R\nlet pair = /\\A B. \\a:A. \\b:B. /\\R. \\k:A -> B -> R. k a b\n';
    expect(typeIn(PAIR + 'pair')).toBe('∀A B. A → B → Pair A B');
    expect(typeIn(PAIR + 'let first = /\\A B. \\p:Pair A B. p [A] (\\a:A. \\b:B. a)\nfirst [Nat] [Bool] (pair [Nat] [Bool] 1 true)')).toBe('Nat');
    expect(typeIn(PAIR + 'let first = /\\A B. \\p:Pair A B. p [A] (\\a:A. \\b:B. a)\nfirst [Nat] [Bool] (pair [Bool] [Nat] true 1)')).toContain('expects an argument of type Pair Nat Bool');
    // the ≡ the checker used is recorded in the derivation
    const { items } = prog(PAIR + 'let first = /\\A B. \\p:Pair A B. p [A] (\\a:A. \\b:B. a)\nfirst [Nat] [Bool] (pair [Nat] [Bool] 1 true)');
    const d = items[items.length - 1].derivation;
    expect(d.rule).toBe('T-App');
    expect(d.conv!.map(([S, U]) => `${printType(S)} ≡ ${printType(U)}`)).toEqual(['∀R. (Nat → Bool → R) → R ≡ Pair Nat Bool']);
    // first [Nat] checks that Nat has the kind the ∀ expects
    expect(d.premises[0].premises[0].kinding!.map((k) => `${printType(k.type)} :: ${printKind(k.kind!)}`)).toEqual(['Nat :: *']);
    // annotations must have kind *, type arguments the kind the ∀ expects
    expect(typeIn('type L A = A\n\\x:L. x')).toContain('L has kind * ⇒ *: it is a type operator, not a type');
    expect(typeIn('let f = /\\F :: * -> *. \\x:F Nat. x\nf [Nat]')).toContain('needs a type of kind * ⇒ *, but Nat has kind *');
    expect(typeIn('let f = /\\F :: * -> *. \\x:F Nat. x\nf [\\A. A * A] (1, 2)')).toBe('Nat × Nat');
    // a shape behind a definition is unfolded: fst of a Square
    expect(typeIn('type Square A = A * A\nlet f = \\p:Square Nat. fst p\nf (1, 2)')).toBe('Nat');
    // the escape check looks at the normal form: (λA. Nat) X doesn't mention X
    expect(typeIn('type K A = Nat\nlet p = {*Bool, true} as exists X. X\nlet {X, x} = p in (\\n:K X. n) 0')).toBe('K X');
  });

  it('folds types back into the definitions, for display', () => {
    const { tds } = prog('type List A = forall R. (A -> R -> R) -> R -> R\ntype Functor (F :: * -> *) = {map: forall A B. (A -> B) -> F A -> F B}\ntype Id A = A');
    const f = (s: string) => printType(foldDefs(T(s), tds));
    expect(f('forall A. forall R. (A -> R -> R) -> R -> R')).toBe('∀A. List A');
    expect(f('{map: forall A B. (A -> B) -> (forall R. (A -> R -> R) -> R -> R) -> forall R. (B -> R -> R) -> R -> R}')).toBe('Functor List');
    // a part bound inside the match can't become an argument
    expect(f('forall R. (R -> R -> R) -> R -> R')).toBe('∀R. (R → R → R) → R → R');
    // Id would match everything: it is never folded
    expect(f('Nat')).toBe('Nat');
  });

  it('chapter 27, exercise 1: the failure monad', () => {
    const src = `
type Monad (M :: * -> *) = {ret: forall A. A -> M A, bind: forall A B. M A -> (A -> M B) -> M B}
type Maybe A = Unit + A

let maybeM = {
  ret = /\\A. \\a:A. inr a as Maybe A,
  bind = /\\A B. \\m:Maybe A. \\k:A -> Maybe B.
    case m of inl u => inl unit as Maybe B | inr a => k a}

let fail = /\\A. inl unit as Maybe A
let predM = \\n:Nat. if iszero n then fail [Nat] else maybeM.ret [Nat] (pred n)
let minus2 = \\n:Nat. maybeM.bind [Nat] [Nat] (predM n) predM
(minus2 5, minus2 1)
`;
    const { p, tds, items, defs } = prog(src);
    expect(items.map((it) => it.type ? printType(foldDefs(it.type, tds)) : 'error')).toEqual(['Monad Maybe', '∀A. Maybe A', 'Nat → Maybe Nat', 'Nat → Maybe Nat', 'Maybe Nat × Maybe Nat']);
    expect(print(run(p.main!.term, 'cbv', defs, { maxSteps: 20000 }).final)).toBe('(inr 3 as Maybe Nat, inl unit as Maybe Nat)');
  });

  it('runs the examples', () => {
    const expected: Record<string, [string, string]> = {
      'ko-list': ['Nat × Nat', '(3, 1)'],
      'ko-equiv': ['Nat', '1'],
      'ko-compute': ['Nat', '3'],
      'ko-functor': ['Nat × Nat', '(2, 42)'],
      'ko-stack': ['Nat × Nat', '(2, 2)'],
      'ko-leibniz': ['Nat', '5'],
      'eff-state': ['(Nat × Nat) × Nat', '((5, 6), 7)'],
    };
    const badKinds: Record<string, string[]> = { 'ko-kinds': ['Bad', 'Worse'], 'ko-omega': ['Omega', 'Omega2'] };
    const badTypes: Record<string, (string | null)[]> = { 'ko-kinds': ['f', 'g'] };
    for (const e of EXAMPLES.filter((e) => e.level === 'fomega')) {
      const { p, tds, items, defs } = prog(e.source);
      expect(tds.filter((d) => !d.kind).map((d) => d.name), e.id).toEqual(badKinds[e.id] ?? []);
      expect(items.filter((it) => !it.type).map((it) => it.name), e.id).toEqual(badTypes[e.id] ?? []);
      if (!expected[e.id]) { expect(p.main, e.id).toBe(null); continue; }
      expect(typeIn(e.source), e.id).toBe(expected[e.id][0]);
      const r = run(p.main!.term, 'cbv', defs, { maxSteps: 20000 });
      expect(print(r.final), e.id).toBe(expected[e.id][1]);
      // preservation, up to ≡
      const globals = new Map(items.filter((it) => it.name).map((it) => [it.name!, it.type]));
      const want = items[items.length - 1].type!;
      for (const s of r.steps.filter((_, i) => i % 7 === 0)) {
        const U = typeOf(s.after, [], globals, undefined, { closedTypes: true, typeDefs: defsMap(tds) });
        expect(U && equiv(U, want, defsMap(tds)), `${e.id}: ${print(s.after)}`).toBe(true);
      }
    }
  });

  it('the exercises', () => {
    expect(kindOf('type Zero (F :: * -> *) A = A\ntype Succ (N :: (* -> *) -> * -> *) (F :: * -> *) A = F (N F A)\ntype Two = Succ (Succ Zero)\ntype Add (M N :: (* -> *) -> * -> *) (F :: * -> *) A = M F (N F A)\ntype Four = Add Two Two')).toBe('(* ⇒ *) ⇒ * ⇒ *');
    const { tds } = prog('type Zero (F :: * -> *) A = A\ntype Succ (N :: (* -> *) -> * -> *) (F :: * -> *) A = F (N F A)\ntype Two = Succ (Succ Zero)\ntype Add (M N :: (* -> *) -> * -> *) (F :: * -> *) A = M F (N F A)\ntype Four = Add Two Two');
    expect(printType(normalize(tds[4].type, defsMap(tds)))).toBe('λ(F :: * ⇒ *) A. F (F (F (F A)))');
    expect(kindOf('type Exp (M N :: (* -> *) -> * -> *) = N M')).toContain('error');
    const leib = exampleById('ko-leibniz')!.source.replace(/\ncast \[Nat\].*\n$/, '\n');
    expect(typeIn(leib + 'type List A = forall R. (A -> R -> R) -> R -> R\nlet trans = /\\A B C. \\ab:Eq A B. \\bc:Eq B C. bc [\\X. Eq A X] ab\ntrans')).toBe('∀A B C. Eq A B → Eq B C → Eq A C');
    expect(typeIn(leib + 'type List A = forall R. (A -> R -> R) -> R -> R\nlet cong = /\\A B. \\e:Eq A B. e [\\X. Eq (List A) (List X)] (refl [List A])\ncong')).toBe('∀A B. Eq A B → Eq (List A) (List B)');
    const fun = exampleById('ko-functor')!.source.replace(/\n\(head.*\n$/, '\n');
    const either = fun + 'type Either A B = forall R. (A -> R) -> (B -> R) -> R\nlet eitherF = /\\E. {map = /\\A B. \\f:A -> B. \\e:Either E A.\n  /\\R. \\l:E -> R. \\r:B -> R. e [R] l (\\x:A. r (f x))}\nlet right = /\\R. \\l:Bool -> R. \\r:Nat -> R. r 1\nlet out = \\e:Either Bool Nat. e [Nat] (\\b:Bool. 0) (\\n:Nat. n)\nout (incAll [Either Bool] (eitherF [Bool]) right)';
    expect(typeIn(either)).toBe('Nat');
    const { p, defs } = prog(either);
    expect(print(run(p.main!.term, 'cbv', defs, { maxSteps: 20000 }).final)).toBe('2');
    expect(printType(foldDefs(prog(either).items.find((it) => it.name === 'eitherF')!.type!, prog(either).tds))).toBe('∀E. Functor (Either E)');
  });
});
