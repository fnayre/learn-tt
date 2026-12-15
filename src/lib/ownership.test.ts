import { describe, expect, it } from 'vitest';
import { OWN_EXAMPLES, ownExampleById } from './examples';
import { checkOwnSource, parseOwnType, printType, timelineText } from './ownership';

const src = (id: string) => ownExampleById(id)!.source;
/** Each function with a body: ✓, or ✗ and its errors. */
const verdicts = (s: string) => Object.fromEntries(checkOwnSource(s).filter((r) => !r.extern || !r.ok)
  .map((r) => [r.fn.name, r.ok ? '✓' : `✗ ${r.errors.map((e) => `${e.line}: ${e.message}`).join(' / ')}`]));
const timeline = (id: string, fn: string) => timelineText(checkOwnSource(src(id)).find((r) => r.fn.name === fn)!);

/** The externs of the chapter's examples, for the exercises. */
const EXTERNS = `
extern fn open() -> File;
extern fn read(f: &File) -> Int;
extern fn write(f: &mut File, n: Int);
extern fn close(f: File);
extern fn newStr() -> Str;
extern fn len(s: &Str) -> Int;
extern fn newVec() -> Vec;
`;

describe('chapter 24: ownership and borrowing', () => {
  it('parses and prints types', () => {
    expect(printType(parseOwnType("&'a mut Vec"))).toBe("&'a mut Vec");
    expect(printType(parseOwnType('&&Int'))).toBe('&&Int');
    expect(printType(parseOwnType('()'))).toBe('()');
  });

  it('every example: which functions pass, and the errors the chapter quotes', () => {
    for (const e of OWN_EXAMPLES) expect(() => checkOwnSource(e.source)).not.toThrow();
    expect(verdicts(src('own-move'))).toEqual({
      good: '✓', twice: '✗ 13: cannot use f: it was moved on line 12', alias: '✗ 18: cannot use f: it was moved on line 17', forget: '✓', numbers: '✓',
    });
    expect(verdicts(src('own-borrow'))).toEqual({ copyTwice: '✓', readers: '✓', notMut: '✗ 23: cannot borrow f as mutable: declare it with let mut f' });
    expect(verdicts(src('own-conflict'))).toEqual({
      invalidate: '✗ 10: cannot borrow v as mutable, because it is also borrowed as shared: L2, &v on line 9, is used later, on line 11',
      fine: '✓',
      twoWriters: '✗ 23: cannot borrow v as mutable more than once at a time: L1, &mut v on line 22, is used later, on line 24',
      moveBorrowed: '✗ 30: cannot move v while it is borrowed: L1, &v on line 29, is used later, on line 31',
    });
    expect(verdicts(src('own-scope'))).toEqual({
      dangling: '✗ 8: s does not live long enough: it goes out of scope here, but it is still borrowed: L1, &s on line 7, is used later, on line 9',
      fine: '✓',
    });
    expect(verdicts(src('own-lifetimes'))).toEqual({
      first: '✓', longest: '✓', useFirst: '✓',
      useLongest: '✗ 26: b does not live long enough: it goes out of scope here, but it is still borrowed: L2, &b on line 25, is used later, on line 27',
    });
    expect(verdicts(src('own-bodies'))).toEqual({
      wrong: "✗ 5: the result may borrow from y, whose lifetime is 'b, but the signature says it lives for 'a",
      local: '✗ 9: cannot return a reference to s: s is a local variable, dropped when the function returns (L1, &s on line 8)',
      unnamed: "✗ 10: missing lifetime: the result is a reference, but the signature doesn't say whether it borrows from x or y. Name a lifetime: fn unnamed<'a>(…) with &'a on the result and on what it borrows from",
      one: '✓',
    });
  });

  it('elided lifetimes', () => {
    const sig = (id: string, fn: string) => checkOwnSource(src(id)).find((r) => r.fn.name === fn)!.sig.elided;
    expect(sig('own-bodies', 'one')).toBe("fn one<'1>(x: &'1 Str) -> &'1 Str");
    expect(sig('own-lifetimes', 'first')).toBe("fn first<'a, '1>(x: &'a Str, y: &'1 Str) -> &'a Str");
    expect(sig('own-conflict', 'get')).toBe("fn get<'1>(v: &'1 Vec, i: Int) -> &'1 Int");
  });

  it('the timelines the chapter walks through', () => {
    expect(timeline('own-move', 'twice')).toEqual([
      "fn twice() { |  |  | ",
      "  let f = open() |  | f: owned | ",
      "  close(f) | move f | f: moved | ",
      "  close(f) | move f | f: moved |  | ✗ cannot use f: it was moved on line 12",
      "} | f goes out of scope |  | ",
    ]);
    expect(timeline('own-move', 'forget')).toEqual([
      "fn forget() { |  |  | ",
      "  let f = open() |  | f: owned | ",
      "} | drop f |  | ",
    ]);
    expect(timeline('own-borrow', 'readers')).toEqual([
      "fn readers() { |  |  | ",
      "  let f = open() |  | f: owned | ",
      "  let r1 = &f | L1 = &f | f: borrowed by L1; r1: → L1 | L1",
      "  let r2 = &f | L2 = &f | f: borrowed by L1, L2; r1: → L1; r2: → L2 | L1 L2",
      "  let n = read(r1) | copy r1 | f: borrowed by L2; r1: → L1 (dead); r2: → L2; n: owned | L1 L2",
      "  let m = read(r2) | copy r2 | f: owned; r1: → L1 (dead); r2: → L2 (dead); n: owned; m: owned | L2",
      "  close(f) | move f | f: moved; r1: → L1 (dead); r2: → L2 (dead); n: owned; m: owned | ",
      "} | m goes out of scope, n goes out of scope, r2 goes out of scope, r1 goes out of scope, f goes out of scope |  | ",
    ]);
    expect(timeline('own-conflict', 'invalidate')).toEqual([
      "fn invalidate() { |  |  | ",
      "  let mut v = newVec() |  | v: owned | ",
      "  push(&mut v, 1) | L1 = &mut v | v: owned | L1",
      "  let r = get(&v, 0) | L2 = &v | v: borrowed by L2; r: → L2 | L2",
      "  push(&mut v, 2) | L3 = &mut v | v: borrowed by L2; r: → L2 | L2 L3 | ✗ cannot borrow v as mutable, because it is also borrowed as shared: L2, &v on line 9, is used later, on line 11",
      "  let x = *r | read *r | v: owned; r: → L2 (dead); x: owned | L2",
      "} | x goes out of scope, r goes out of scope, drop v |  | ",
    ]);
    expect(timeline('own-conflict', 'fine')).toEqual([
      "fn fine() { |  |  | ",
      "  let mut v = newVec() |  | v: owned | ",
      "  push(&mut v, 1) | L1 = &mut v | v: owned | L1",
      "  let r = get(&v, 0) | L2 = &v | v: borrowed by L2; r: → L2 | L2",
      "  let x = *r | read *r | v: owned; r: → L2 (dead); x: owned | L2",
      "  push(&mut v, x) | L3 = &mut v, copy x | v: owned; r: → L2 (dead); x: owned | L3",
      "} | x goes out of scope, r goes out of scope, drop v |  | ",
    ]);
    expect(timeline('own-scope', 'dangling')).toEqual([
      "fn dangling() { |  |  | ",
      "  let r = { |  |  | ",
      "    let s = newStr() |  | s: owned | ",
      "    &s | L1 = &s | s: borrowed by L1 | L1",
      "  } | drop s | r: → L1 | L1 | ✗ s does not live long enough: it goes out of scope here, but it is still borrowed: L1, &s on line 7, is used later, on line 9",
      "  len(r) | copy r | r: → L1 (dead) | L1",
      "} | r goes out of scope |  | ",
    ]);
    expect(timeline('own-lifetimes', 'useFirst')).toEqual([
      "fn useFirst() { |  |  | ",
      "  let a = newStr() |  | a: owned | ",
      "  let r = { |  | a: owned | ",
      "    let b = newStr() |  | a: owned; b: owned | ",
      "    first(&a, &b) | L1 = &a, L2 = &b | a: borrowed by L1; b: owned | L1 L2",
      "  } | drop b | a: borrowed by L1; r: → L1 | L1",
      "  len(r) | copy r | a: owned; r: → L1 (dead) | L1",
      "} | r goes out of scope, drop a |  | ",
    ]);
    expect(timeline('own-lifetimes', 'useLongest')).toEqual([
      "fn useLongest() { |  |  | ",
      "  let a = newStr() |  | a: owned | ",
      "  let r = { |  | a: owned | ",
      "    let b = newStr() |  | a: owned; b: owned | ",
      "    longest(&a, &b) | L1 = &a, L2 = &b | a: borrowed by L1; b: borrowed by L2 | L1 L2",
      "  } | drop b | a: borrowed by L1; r: → L1, L2 | L1 L2 | ✗ b does not live long enough: it goes out of scope here, but it is still borrowed: L2, &b on line 25, is used later, on line 27",
      "  len(r) | copy r | a: owned; r: → L1, L2 (dead) | L1 L2",
      "} | r goes out of scope, drop a |  | ",
    ]);
    expect(timeline('own-bodies', 'local')).toEqual([
      "fn local<'a>(x: &'a Str) -> &'a Str { |  | x: → 'a (dead) | ",
      "  let s = newStr() |  | x: → 'a (dead); s: owned | ",
      "  &s | L1 = &s | x: → 'a (dead); s: borrowed by L1 | L1",
      "} | drop s, x goes out of scope |  | L1 | ✗ cannot return a reference to s: s is a local variable, dropped when the function returns (L1, &s on line 8)",
    ]);
  });

  it('the exercises', () => {
    const ex = (body: string) => verdicts(EXTERNS + body);
    // exercise 1
    expect(ex(`
fn e1() {
  let mut f = open();
  let r = &mut f;
  write(r, 1);
  let n = read(&f);
  close(f);
}
fn e2() {
  let mut f = open();
  let r = &mut f;
  let n = read(&f);
  write(r, 1);
  close(f);
}
fn e3() {
  let f = open();
  let r = &f;
  close(f);
}
fn e4() {
  let f = open();
  let r = &f;
  close(f);
  read(r);
}`)).toEqual({
      e1: '✓',
      e2: '✗ 20: cannot borrow f as shared, because it is also borrowed as mutable: L1, &mut f on line 19, is used later, on line 21',
      e3: '✓',
      e4: '✗ 32: cannot move f while it is borrowed: L1, &f on line 31, is used later, on line 33',
    });
    // exercise 2
    const maybe = EXTERNS + `
fn maybe(c: Bool) {
  let f = open();
  if c {
    close(f);
  }
  close(f);
}
fn maybe2(c: Bool) {
  let f = open();
  if c {
    close(f);
  }
}
fn both(c: Bool) {
  let f = open();
  if c {
    close(f);
  } else {
    close(f);
  }
}`;
    expect(verdicts(maybe)).toEqual({ maybe: '✗ 15: cannot use f: it may have been moved on line 13, in one branch of an if', maybe2: '✓', both: '✓' });
    expect(timelineText(checkOwnSource(maybe).find((r) => r.fn.name === 'maybe2')!).at(-1)).toBe("} | drop f if it wasn't moved, c goes out of scope |  | ");
    // exercise 3
    expect(ex(`
fn choose<'a>(c: Bool, x: &'a Str, y: &'a Str) -> &'a Str {
  if c { x } else { y }
}
fn choose0(c: Bool, x: &Str, y: &Str) -> &Str {
  if c { x } else { y }
}`)).toEqual({
      choose: '✓',
      choose0: "✗ 13: missing lifetime: the result is a reference, but the signature doesn't say whether it borrows from x or y. Name a lifetime: fn choose0<'a>(…) with &'a on the result and on what it borrows from",
    });
    // exercise 4
    expect(ex(`
fn first2<'a>(x: &'a Str, y: &Str) -> &'a Str {
  y
}`)).toEqual({ first2: "✗ 12: the result may borrow from y, whose lifetime is '1, but the signature says it lives for 'a" });
    // exercise 5
    const reset = EXTERNS + `
fn reset(v: &mut Vec) {
  *v = newVec();
}
fn take(v: &mut Vec) -> Vec {
  let w = *v;
  w
}`;
    expect(verdicts(reset)).toEqual({ reset: '✓', take: '✗ 14: cannot move out of *v: Vec is not Copy, and a reference only lends its value' });
    expect(timelineText(checkOwnSource(reset).find((r) => r.fn.name === 'reset')!)[1]).toBe("  *v = newVec() | drop the old *v, write *v | v: → '1 (dead) | ");
  });

  it('more rules: assignment, writing through a reference, reborrowing, shadowing', () => {
    expect(verdicts(EXTERNS + `
fn assignBorrowed() {
  let mut n = 1;
  let r = &n;
  n = 2;
  let m = *r;
}
fn readWhileMut() {
  let mut n = 1;
  let r = &mut n;
  let m = n;
  *r = 2;
}
fn writeShared() {
  let n = 1;
  let r = &n;
  *r = 2;
}
fn moveMut() {
  let mut n = 1;
  let r = &mut n;
  let q = r;
  *r = 3;
}
fn reassign() {
  let mut s = newStr();
  let t = s;
  s = newStr();
  len(&s);
}
fn shadow() {
  let f = open();
  let f = f;
  close(f);
}
fn typeError() {
  len(1);
}`)).toEqual({
      assignBorrowed: '✗ 13: cannot assign to n while it is borrowed: L1, &n on line 12, is used later, on line 14',
      readWhileMut: '✗ 19: cannot use n while it is mutably borrowed: L1, &mut n on line 18, is used later, on line 20',
      writeShared: '✗ 25: cannot assign through *r: r is a shared reference (&Int), not &mut',
      moveMut: '✗ 31: cannot assign through r: it was moved on line 30',
      reassign: '✓',
      shadow: '✓',
      typeError: '✗ 45: mismatched types: argument s of len should be &Str, but it is Int',
    });
    // a &mut passed to a function is reborrowed; the result keeps the reborrow alive
    expect(verdicts(`
extern fn first(v: &mut File) -> &mut Int;
fn reb(f: &mut File) {
  let a = first(f);
  let b = first(f);
  *a = 1;
}`).reb).toBe('✗ 5: cannot borrow f as mutable more than once at a time: L1, &mut *f on line 4, is used later, on line 6');
  });
});
