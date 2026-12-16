import { describe, expect, it } from 'vitest';
import { SEP_EXAMPLES, sepExampleById } from './examples';
import { checkEntailment, heapView, parseAssertion, printAssertion, printAtom, tryParseSep, verdictText, verifySource } from './seplogic';

const src = (id: string) => sepExampleById(id)!.source;
const verdicts = (s: string) => Object.fromEntries(verifySource(s).map((r) => [r.proc.name, verdictText(r)]));
const result = (s: string, proc: string) => verifySource(s).find((r) => r.proc.name === proc)!;
/** The trace of a procedure: each line's statement and its symbolic heaps. */
const trace = (s: string, proc: string) => result(s, proc).trace.map((t) => `${t.text} | ${t.states.map(printAssertion).join(' ‖ ')}`);
const entails = (a: string, b: string) => { const r = checkEntailment(a, b); return r.ok ? `frame ${r.frame.map(printAtom).join(' * ') || 'emp'}` : `✗ ${r.reason}`; };
const bad = (s: string) => { const r = tryParseSep(s); return r.ok ? 'ok' : `${r.error.line}: ${r.error.message}`; };

describe('chapter 26: separation logic', () => {
  it('parses and prints assertions', () => {
    expect(printAssertion(parseAssertion('p |-> 0 * q |-> {val: 1, next: null} * x != null * list(x) * lseg(x, y)'))).toBe('p ↦ 0 * q ↦ {val: 1, next: null} * list(x) * lseg(x, y) * x != null');
    expect(printAssertion(parseAssertion('emp'))).toBe('emp');
    expect(printAssertion(parseAssertion('p ↦ _'))).toBe('p ↦ _');
    expect(bad('proc f(x) { x := 1; }')).toBe('1: x is a parameter, and parameters can\'t be assigned: copy it into a local variable first');
    expect(bad('proc f() { y := p.next + 1; }')).toBe('1: reading p.next must be a statement of its own: x := p.next; then use x');
    expect(bad('proc f() { while p.next != null invariant emp { skip; } }')).toBe('1: a condition can\'t read the heap: read the cell into a variable first, as in t := p.next;');
    expect(bad('proc f() { g(); }')).toBe('1: there is no procedure named g');
    expect(bad('proc f() { x := 2 * y; }')).toBe('1: this language has no multiplication: * is for pointers and for separating assertions');
    expect(bad('proc f() { while x != null { skip; } }')).toBe('1: a loop needs an invariant: while c invariant … { … }');
  });

  it('entailment and frame inference', () => {
    expect(entails('p |-> 1 * q |-> 2', 'p |-> 1')).toBe('frame q ↦ 2');
    expect(entails('p |-> 1 * p == q', 'q |-> 1')).toBe('frame emp');
    expect(entails('p |-> 1', 'p |-> n')).toBe('frame emp');
    expect(entails('x |-> {val: 1, next: y} * list(y)', 'list(x)')).toBe('frame emp');
    expect(entails('lseg(x, y) * lseg(y, null)', 'list(x)')).toBe('frame emp');
    // Not valid: z could be inside the first segment.
    expect(entails('lseg(x, y) * lseg(y, z)', 'lseg(x, z)')).toBe('✗ lseg(x, z): lseg(x, y) could go through z, since nothing says that z is null or another cell');
    expect(entails('p |-> 1', 'p |-> 2')).toBe('✗ p ↦ 2: the cell at p holds 1, and 1 == 2 can\'t be proved');
    // Contradictory heaps entail anything.
    expect(entails('p |-> 1 * p |-> 1', 'q |-> 5')).toBe('frame emp');
  });

  it('every example: which procedures are verified, and the messages the chapter quotes', () => {
    for (const e of SEP_EXAMPLES) expect(() => verifySource(e.source)).not.toThrow();
    expect(verdicts(src('sep-cells'))).toEqual({
      setP: '✓', swap: '✓',
      setAlias: '✗ postcondition (line 11): q ↦ 0: the cell at q is already used for p ↦ 1, and * needs separate parts of the heap',
    });
    expect(verdicts(src('sep-faults'))).toEqual({
      useAfterFree: '✗ memory fault (line 6): *p: the heap has no cell there (it was never allocated, or it was freed)',
      doubleFree: '✗ memory fault (line 13): free p: the heap has no cell there (it was never allocated, or it was freed)',
      nullDeref: '✗ memory fault (line 20): *p: p is null',
      leak: '✗ memory leak (line 27): p ↦ 1 is still owned at the end, and the postcondition doesn\'t mention it: nobody can free it any more',
      ok: '✓',
    });
    expect(verdicts(src('sep-frame'))).toEqual({
      incr: '✓', incrBoth: '✓',
      incrTwice: '✗ precondition of the call (line 20): incrBoth\'s precondition p ↦ a * q ↦ b doesn\'t hold: r ↦ b₁: the cell at r is already used for r ↦ a₁, and * needs separate parts of the heap',
    });
    expect(verdicts(src('sep-lists'))).toEqual({
      push: '✓', length: '✓', freeList: '✓',
      dropHead: '✗ memory leak (line 42): x ↦ {val: v₁, next: y} is still owned at the end, and the postcondition doesn\'t mention it: nobody can free it any more',
    });
    expect(verdicts(src('sep-reverse'))).toEqual({
      reverse: '✓',
      reverseBug: '✗ invariant preserved by the body (line 31): list(t): the list at t is already used for list(p), and * needs separate parts of the heap',
    });
  });

  it('the traces the chapter walks through', () => {
    expect(trace(src('sep-cells'), 'swap')).toEqual([
      'proc swap(p, q) | p ↦ a * q ↦ b',
      'x := *p; | p ↦ a * q ↦ b * x == a',
      'y := *q; | p ↦ a * q ↦ b * x == a * y == b',
      '*p := y; | p ↦ y * q ↦ b * x == a * y == b',
      '*q := x; | p ↦ y * q ↦ x * x == a * y == b',
      '} | p ↦ y * q ↦ x * x == a * y == b',
    ]);
    const both = result(src('sep-frame'), 'incrBoth');
    expect(both.trace.map((t) => t.note ?? '').slice(1, 3)).toEqual(['frame: q ↦ b', 'frame: p ↦ a + 1']);
    expect(trace(src('sep-frame'), 'incrBoth').slice(1)).toEqual([
      'incr(p); | p ↦ a + 1 * q ↦ b',
      'incr(q); | q ↦ b + 1 * p ↦ a + 1',
      '} | q ↦ b + 1 * p ↦ a + 1',
    ]);
    expect(trace(src('sep-lists'), 'length').slice(3, 9)).toEqual([
      'while p != null | lseg(x, p) * list(p) * n >= 0',
      'loop body starts | lseg(x, p) * list(p) * n >= 0 * p != null',
      'p := p.next; | lseg(x, p₁) * p₁ ↦ {val: v₁, next: p} * list(p) * n >= 0',
      'n := n + 1; | lseg(x, p₁) * p₁ ↦ {val: v₁, next: p} * list(p) * n >= 1',
      '} (back to the condition) | lseg(x, p₁) * p₁ ↦ {val: v₁, next: p} * list(p) * n >= 1',
      'after the loop | lseg(x, p) * n >= 0 * p == null',
    ]);
    expect(trace(src('sep-reverse'), 'reverse').slice(3, 10)).toEqual([
      'while p != null | list(p) * list(y)',
      'loop body starts | list(p) * list(y) * p != null',
      't := p.next; | p ↦ {val: v₁, next: t} * list(t) * list(y)',
      'p.next := y; | p ↦ {val: v₁, next: y} * list(t) * list(y)',
      'y := p; | p ↦ {val: v₁, next: y₁} * list(t) * list(y₁) * y == p',
      'p := t; | y ↦ {val: v₁, next: y₁} * list(t) * list(y₁) * p == t',
      '} (back to the condition) | y ↦ {val: v₁, next: y₁} * list(t) * list(y₁) * p == t',
    ]);
    // reverseBug loses the rest of the list: list(n₁) is still in the heap, with nothing pointing to it.
    expect(trace(src('sep-reverse'), 'reverseBug')[9]).toBe('} (back to the condition) | y ↦ {val: v₁, next: t} * list(n₁) * list(t) * p == t');
  });

  it('heap diagrams: one box per part, arrows, names and frames', () => {
    const r = result(src('sep-reverse'), 'reverse');
    const row = r.trace[8];
    const view = heapView(row.states[0], r.vars);
    expect(view.nodes.map((n) => `${n.label} [${n.names.join(',')}]`)).toEqual(['y', 'list(t) [p,t]', 'list(y₁) []'].map((s) => s === 'y' ? 'y [y]' : s));
    // The cell at y points to the list y₁: one row; the list at t is a row of its own.
    expect(view.rows).toEqual([[0, 2], [1]]);
    const both = result(src('sep-frame'), 'incrBoth');
    const v1 = heapView(both.trace[1].states[0], both.vars, both.trace[1].frames![0]);
    expect(v1.nodes.map((n) => `${printAtom(n.atom)}${n.frame ? ' (frame)' : ''}`)).toEqual(['p ↦ a + 1', 'q ↦ b (frame)']);
  });

  it('the exercises', () => {
    expect(verdicts(`
proc f1(p, q) requires p |-> 1 * p |-> 1 ensures false { skip; }
proc f2(p, q) requires p |-> 1 * q |-> 1 * p == q ensures false { skip; }
proc f3(p, q) requires p |-> 1 * p == null ensures false { skip; }
proc f4(p, q) requires p |-> 1 * q |-> 1 ensures false { skip; }
`)).toEqual({ f1: '✓', f2: '✓', f3: '✓', f4: '✗ postcondition (line 5): false can\'t be proved' });
    // Exercise 3.
    const pop = (pre: string) => `proc pop(x) returns y\n  requires ${pre}\n  ensures list(y)\n{\n  y := x.next;\n  free x;\n}\n`;
    expect(verdicts(pop('list(x) * x != null'))).toEqual({ pop: '✓' });
    expect(verdicts(pop('list(x)'))).toEqual({ pop: '✗ memory fault (line 5): x might be null: list(x) might be empty, so there may be no cell at x' });
    // Exercise 4.
    const append = (inv: string) => `
proc append(x, y) returns z
  requires list(x) * list(y)
  ensures list(z)
{
  if x == null {
    z := y;
  } else {
    p := x;
    t := p.next;
    while t != null
      invariant ${inv}
    {
      p := t;
      t := p.next;
    }
    p.next := y;
    z := x;
  }
}`;
    expect(verdicts(append('list(t) * list(y)'))).toEqual({
      append: '✗ memory leak (line 16): the body leaves p ↦ {val: v₂, next: t}, which the invariant doesn\'t mention: it is lost at the next iteration / memory fault (line 17): p.next: the heap has no cell there (it was never allocated, or it was freed)',
    });
    expect(verdicts(append('lseg(x, p) * p |-> {val: _, next: t} * list(t) * list(y)'))).toEqual({ append: '✓' });
    // Exercise 5.
    const rec = `
proc freeRec(x)
  requires list(x)
  ensures emp
{
  if x != null {
    t := x.next;
    free x;
    freeRec(t);
  }
}
proc freeRec2(x)
  requires list(x)
  ensures emp
{
  if x != null {
    t := x.next;
    freeRec2(t);
    free x;
  }
}`;
    expect(verdicts(rec)).toEqual({ freeRec: '✓', freeRec2: '✓' });
    const r2 = result(rec, 'freeRec2');
    expect(r2.trace.find((t) => t.text === 'freeRec2(t);')!.note).toBe('frame: x ↦ {val: v₁, next: t}');
    expect(result(rec, 'freeRec').trace.find((t) => t.text === 'freeRec(t);')!.note).toBe('frame: emp');
  });

  it('soundness checks: the frame is kept, and wrong claims are rejected', () => {
    expect(verdicts(`
proc incr(p) requires p |-> v ensures p |-> v + 1 { x := *p; *p := x + 1; }
proc wrong(p, q) requires p |-> 0 * q |-> 0 ensures p |-> 0 * q |-> 0 { incr(p); }
proc loopFrame(p, q) requires p |-> 0 * q |-> 5 ensures p |-> 0 * q |-> 5 {
  i := 0;
  while i < 3 invariant p |-> 0 { i := i + 1; }
}
proc twoReads(p) requires p |-> a ensures p |-> a { x := *p; y := *p; *p := y; *p := x; }
`)).toEqual({
      incr: '✓',
      wrong: '✗ postcondition (line 3): p ↦ 0: the cell at p holds 1, and 1 == 0 can\'t be proved',
      loopFrame: '✓',
      twoReads: '✓',
    });
  });
});
