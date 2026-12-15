import { describe, expect, it } from 'vitest';
import { HOARE_EXAMPLES, hoareExampleById } from './examples';
import { decide, outlineText, parseArgs, parseFormula, parseHoare, printFormula, runProc, tryParseHoare, verdictText, verifySource, wp } from './hoare';

const src = (id: string) => hoareExampleById(id)!.source;
const verdicts = (s: string) => Object.fromEntries(verifySource(s).map((r) => [r.proc.name, verdictText(r)]));
const outline = (id: string, proc: string) => outlineText(verifySource(src(id)).find((r) => r.proc.name === proc)!);
const run = (s: string, proc: string, args: string) => runProc(parseHoare(s).procs.find((p) => p.name === proc)!, parseArgs(args));
const valid = (hyps: string[], goal: string) => decide(hyps.map(parseFormula), parseFormula(goal)).status;

describe('chapter 25: Hoare logic', () => {
  it('parses and prints formulas', () => {
    expect(printFormula(parseFormula('!(x >= y) && (a == 1 || b < 2) ==> c != 0'))).toBe('!(x >= y) && (a == 1 || b < 2) ==> c != 0');
    expect(printFormula(parseFormula('(x + 1) * 2 > y - (z - 1)'))).toBe('(x + 1)*2 > y - (z - 1)');
    expect(printFormula(parseFormula('(x > 0)'))).toBe('x > 0');
    const bad = (s: string) => { const r = tryParseHoare(s); return r.ok ? 'ok' : `${r.error.line}: ${r.error.message}`; };
    expect(bad('proc f(x) { x = 1; }')).toBe('1: unexpected =: write := to assign, and == to compare');
    expect(bad('proc f(x) { y := old(x); }')).toBe('1: old(…) can only be used in specifications');
    expect(bad('proc f(x) ensures old(y) == 1 { skip; }')).toBe('1: old(y): y is not a parameter of the procedure');
    expect(bad('proc f(x) ensures 0 < x < 2 { skip; }')).toBe('1: chained comparisons are not allowed: write a < b && b < c');
  });

  it('the decision procedure', () => {
    expect(valid(['x >= 0'], 'x + 1 > 0')).toBe('proved');
    expect(valid(['x >= -1'], 'x + 1 > 0')).toBe('failed');
    // Integers: no value strictly between 0 and 1.
    expect(valid(['x > 0', 'x < 2'], 'x == 1')).toBe('proved');
    expect(valid(['2*x == 1'], 'false')).toBe('proved');
    // i <= n and i >= n give i = n, which is substituted inside products.
    expect(valid(['i <= n', '!(i < n)', '2*s == i*(i+1)'], '2*s == n*(n+1)')).toBe('proved');
    // Products are unknowns of their own: x*x >= 0 is true but out of reach, and has no counterexample.
    expect(valid([], 'x*x >= 0')).toBe('unknown');
    expect(decide([parseFormula('x > y')], parseFormula('x > y + 1')).cex).toEqual([['x', 0], ['y', -1]]);
  });

  it('every example: which procedures are verified, and the counterexamples the chapter quotes', () => {
    for (const e of HOARE_EXAMPLES) expect(() => verifySource(e.source)).not.toThrow();
    expect(verdicts(src('hoare-swap'))).toEqual({
      swap: '✓', swapArith: '✓',
      swapWrong: '✗ postcondition (line 18): y == old(x) fails for old(x) = 0, old(y) = -1, x = 0, y = -1',
    });
    expect(verdicts(src('hoare-wp'))).toEqual({
      inc: '✓', twoSteps: '✓', tooWeak: '✗ postcondition (line 16): x + 1 > 0 fails for x = -1',
    });
    expect(verdicts(src('hoare-if'))).toEqual({
      max: '✓', abs: '✓',
      absWrong: '✗ postcondition (line 22): r >= 0 fails for r = -1, x = 0 / postcondition (line 22): r == x || r == -x fails for r = -1, x = 0',
    });
    expect(verdicts(src('hoare-loop'))).toEqual({
      sum: '✓ partial',
      sumWeak: '✗ postcondition (line 19): 2*s == n*(n + 1) fails for i = 1, n = -1, s = 1',
      sumWrong: '✗ the loop body preserves the invariant (line 39): 2*(s + i) == (i + 1)*(i + 1 + 1) fails for i = 0, n = 1, s = 0',
    });
    expect(verdicts(src('hoare-term'))).toEqual({
      forever: '✓ partial',
      divide: '✗ the body decreases the variant (line 20): r - y < v₀ fails for q = 0, r = 0, v₀ = 0, x = 0, y = 0',
    });
  });

  it('the proof outlines the chapter walks through', () => {
    expect(outline('hoare-wp', 'twoSteps')).toEqual([
      'proc twoSteps(x)',
      '  { x >= 0 }',
      '  ⇒ ✓ { x*2 + 1 > x }',
      '  y := x*2;',
      '  { y + 1 > x }',
      '  z := y + 1;',
      '  { z > x }',
    ]);
    expect(outline('hoare-if', 'max')).toEqual([
      'proc max(x, y)',
      '  { true }',
      '  ⇒ ✓ { (x >= y ==> x >= x && x >= y && (x == x || x == y)) && (!(x >= y) ==> y >= x && y >= y && (y == x || y == y)) }',
      '  if x >= y {',
      '    { x >= x && x >= y && (x == x || x == y) }',
      '    m := x;',
      '    { m >= x && m >= y && (m == x || m == y) }',
      '  } else {',
      '    { y >= x && y >= y && (y == x || y == y) }',
      '    m := y;',
      '    { m >= x && m >= y && (m == x || m == y) }',
      '  }',
      '  { m >= x && m >= y && (m == x || m == y) }',
    ]);
    expect(outline('hoare-loop', 'sum')).toEqual([
      'proc sum(n)',
      '  { n >= 0 }',
      '  ⇒ ✓ { 0 <= 0 && 0 <= n && 2*0 == 0*(0 + 1) }',
      '  i := 0;',
      '  { 0 <= i && i <= n && 2*0 == i*(i + 1) }',
      '  s := 0;',
      '  { 0 <= i && i <= n && 2*s == i*(i + 1) }',
      '  while i < n',
      '    invariant 0 <= i && i <= n',
      '    invariant 2*s == i*(i + 1)',
      '  {',
      '    { 0 <= i && i <= n && 2*s == i*(i + 1) && i < n }',
      '    ⇒ ✓ { 0 <= i + 1 && i + 1 <= n && 2*(s + (i + 1)) == (i + 1)*(i + 1 + 1) }',
      '    i := i + 1;',
      '    { 0 <= i && i <= n && 2*(s + i) == i*(i + 1) }',
      '    s := s + i;',
      '    { 0 <= i && i <= n && 2*s == i*(i + 1) }',
      '  }',
      '  { 0 <= i && i <= n && 2*s == i*(i + 1) && !(i < n) }',
      '  ⇒ ✓ { 2*s == n*(n + 1) }',
    ]);
  });

  it('runs', () => {
    const r = run(src('hoare-loop'), 'sum', 'n = 4');
    expect(r.outcome).toBe('ok');
    expect(r.rows.at(-1)!.env).toEqual([['n', 4], ['i', 4], ['s', 10]]);
    expect(run(src('hoare-loop'), 'sumWrong', 'n = 4').message).toBe('the invariant on line 39 is false');
    expect(run(src('hoare-loop'), 'sum', 'n = -1').outcome).toBe('pre');
    expect(run(src('hoare-term'), 'forever', 'x = 17').outcome).toBe('steps');
    expect(run(src('hoare-term'), 'forever', 'x = 42').outcome).toBe('ok');
    expect(run(src('hoare-term'), 'divide', 'x = 17, y = 5').rows.at(-1)!.env).toEqual([['x', 17], ['y', 5], ['q', 3], ['r', 2]]);
    expect(run(src('hoare-if'), 'absWrong', 'x = 3').message).toBe('r is read before it is assigned');
    expect(run(src('hoare-swap'), 'swapWrong', 'x = 3, y = 5').message).toBe('the postcondition on line 18 is false');
  });

  it('the fix of divide in the text', () => {
    const fixed = src('hoare-term').replace('invariant x == q*y + r && 0 <= r', 'invariant x == q*y + r && 0 <= r && y > 0');
    expect(verdicts(fixed).divide).toBe('✓');
  });

  it('exercise 1: a weakest precondition by hand', () => {
    const p = parseHoare('proc f(x, y) { x := x + y; y := x * 2; }').procs[0];
    expect(printFormula(wp(p.body, parseFormula('y > x')))).toBe('(x + y)*2 > x + y');
    expect(valid(['(x + y)*2 > x + y'], 'x + y > 0')).toBe('proved');
    expect(valid(['x + y > 0'], '(x + y)*2 > x + y')).toBe('proved');
    expect(verdicts('proc f(x, y) requires x + y > 0 ensures y > x { x := x + y; y := x * 2; }').f).toBe('✓');
    expect(verdicts('proc f(x, y) requires x + y >= 0 ensures y > x { x := x + y; y := x * 2; }').f).toBe('✗ postcondition (line 1): (x + y)*2 > x + y fails for x = 0, y = 0');
  });

  it('exercise 2: the invariant of sumWrong, and the fix of the program', () => {
    const s = src('hoare-loop');
    const inv = s.replace(/(proc sumWrong[\s\S]*?)invariant 2\*s == i\*\(i\+1\)/, '$1invariant 2*s == i*(i-1)');
    expect(verdicts(inv).sumWrong).toBe('✗ postcondition (line 33): 2*s == n*(n + 1) fails for i = 1, n = 1, s = 0');
    expect(run(s, 'sumWrong', 'n = 4').rows.length).toBeGreaterThan(0);
    const fixed = inv.replace(/(proc sumWrong[\s\S]*?)while i < n\n    invariant 0 <= i && i <= n/, '$1while i <= n\n    invariant 0 <= i && i <= n + 1');
    expect(verdicts(fixed).sumWrong).toBe('✓ partial');
  });

  it('exercise 3: multiplication', () => {
    const mult = (inv: string) => `proc mult(a, b)
  requires b >= 0
  ensures p == a*b
{
  p := 0;
  i := 0;
  while i < b
    ${inv}
  {
    p := p + a;
    i := i + 1;
  }
}
`;
    expect(verdicts(mult('invariant true')).mult).toBe('✗ postcondition (line 3): p == a*b fails for a = -1, b = -1, i = -1, p = -1');
    expect(verdicts(mult('invariant p == a*i')).mult).toMatch(/^✗ postcondition/);
    expect(verdicts(mult('invariant 0 <= i && i <= b && p == a*i\n    decreases b - i')).mult).toBe('✓');
  });

  it('exercise 4: the weakest precondition of a conditional', () => {
    const f = (pre: string) => verdicts(`proc f(x)
  requires ${pre}
  ensures y >= 10
{
  if x > 5 {
    y := x * 2;
  } else {
    y := x + 8;
  }
}
`).f;
    expect(f('x >= 2')).toBe('✓');
    expect(f('x >= 1')).toBe('✗ postcondition (line 3): x + 8 >= 10 fails for x = 1');
    expect(f('x >= 2 || x > 100')).toBe('✓');
  });
});
