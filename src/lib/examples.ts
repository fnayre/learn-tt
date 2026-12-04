// Example programs used by the chapters' widgets (and checked by the tests).

import type { Level } from './syntax';

export interface Example { id: string; title: string; level: Level; source: string }

const ex = (level: Level, id: string, title: string, source: string): Example => ({ id, title, level, source: source.trim() + '\n' });

export const EXAMPLES: Example[] = [
  // ---------- chapter 1: arith ----------
  ex('arith', 'arith-first', 'A first program', `
-- Booleans, natural numbers, and if.
if iszero (pred 1) then succ 0 else 0
`),
  ex('arith', 'arith-nested', 'Inside out', `
-- The next step happens deep inside the term:
-- E-Succ and E-Pred say where to look.
succ (pred (succ (pred 2)))
`),
  ex('arith', 'arith-stuck', 'Going wrong', `
-- succ of a boolean: no rule applies.
succ (if iszero 0 then false else 1)
`),
  ex('arith', 'arith-if0', 'A number as a condition', `
if 0 then 1 else 2
`),
  ex('arith', 'arith-false-alarm', 'A false alarm', `
-- This program runs fine. The type checker rejects it anyway.
if true then 0 else false
`),
  ex('arith', 'arith-iszero-bool', 'Nested tests', `
if iszero (pred (succ 0))
  then iszero (succ 0)
  else false
`),

  // ---------- chapter 2: untyped λ-calculus ----------
  ex('untyped', 'lc-id', 'The identity', `
-- λx. x returns its argument. Applied to itself, it returns itself.
(\\x. x) (\\y. y)
`),
  ex('untyped', 'lc-apply', 'Functions as arguments', `
let id = \\x. x
let apply = \\f a. f a
let twice = \\f a. f (f a)
twice apply id
`),
  ex('untyped', 'lc-capture', 'Variable capture', `
-- Substituting y for x under λy would capture it.
-- Watch the inner y get renamed (normal order reduces under λ).
\\y. (\\x. \\y. x) y
`),
  ex('untyped', 'lc-omega', 'Ω: a term that never finishes', `
let omega = (\\x. x x) (\\x. x x)
omega
`),
  ex('untyped', 'lc-lazy', 'Strategies disagree', `
let K = \\x y. x
let I = \\x. x
let omega = (\\x. x x) (\\x. x x)
-- K I ignores its argument. Does evaluation notice?
K I omega
`),
  ex('untyped', 'lc-bools', 'Church booleans', `
let true = \\t f. t
let false = \\t f. f
let if = \\b t f. b t f
let not = \\b. b false true
let and = \\a b. a b false
let or = \\a b. a true b
and true (not false)
`),
  ex('untyped', 'lc-numerals', 'Church numerals', `
-- A number n is "apply f n times". The literals 0, 1, 2, …
-- stand for these terms; write them out to see.
let zero = \\f x. x
let one = \\f x. f x
let two = \\f x. f (f x)
let succ = \\n f x. f (n f x)
let plus = \\m n f x. m f (n f x)
let mult = \\m n f. m (n f)
let exp = \\m n. n m
plus two (mult 2 3)
`),
  ex('untyped', 'lc-pairs', 'Pairs', `
let true = \\t f. t
let false = \\t f. f
let pair = \\a b s. s a b
let fst = \\p. p true
let snd = \\p. p false
let swap = \\p. pair (snd p) (fst p)
fst (swap (pair 1 2))
`),
  ex('untyped', 'lc-pred', 'The predecessor', `
let true = \\t f. t
let false = \\t f. f
let pair = \\a b s. s a b
let fst = \\p. p true
let snd = \\p. p false
let succ = \\n f x. f (n f x)
-- (a, b) ↦ (b, b+1), starting from (0, 0), n times: the first is n−1.
let shift = \\p. pair (snd p) (succ (snd p))
let pred = \\n. fst (n shift (pair 0 0))
pred 3
`),
  ex('untyped', 'lc-fact', 'Recursion with Y', `
let true = \\t f. t
let false = \\t f. f
let iszero = \\n. n (\\x. false) true
let succ = \\n f x. f (n f x)
let mult = \\m n f. m (n f)
let pair = \\a b s. s a b
let fst = \\p. p true
let snd = \\p. p false
let shift = \\p. pair (snd p) (succ (snd p))
let pred = \\n. fst (n shift (pair 0 0))
let Y = \\f. (\\x. f (x x)) (\\x. f (x x))
-- fact is the fixed point of this function: no definition mentions itself.
let fact = Y (\\fact n. iszero n 1 (mult n (fact (pred n))))
fact 3
`),
  ex('untyped', 'lc-fact-cbv', 'Recursion under call-by-value', `
let true = \\t f. t
let false = \\t f. f
let iszero = \\n. n (\\x. false) true
let succ = \\n f x. f (n f x)
let mult = \\m n f. m (n f)
let pair = \\a b s. s a b
let fst = \\p. p true
let snd = \\p. p false
let shift = \\p. pair (snd p) (succ (snd p))
let pred = \\n. fst (n shift (pair 0 0))
-- Z is Y with the self-application x x delayed behind a λ.
let Z = \\f. (\\x. f (\\v. x x v)) (\\x. f (\\v. x x v))
-- Both branches are delayed too (λd. …), and the chosen one is forced with I.
let I = \\x. x
let fact = Z (\\fact n. iszero n (\\d. 1) (\\d. mult n (fact (pred n))) I)
fact 3
`),

  // ---------- chapter 3: simply typed λ-calculus ----------
  ex('stlc', 'st-twice', 'Twice', `
let twice = \\f:Nat->Nat. \\x:Nat. f (f x)
let add2 = twice (\\n:Nat. succ n)
add2 3
`),
  ex('stlc', 'st-bool', 'Boolean functions', `
let not = \\b:Bool. if b then false else true
let and = \\a:Bool. \\b:Bool. if a then b else false
let isOne = \\n:Nat. and (not (iszero n)) (iszero (pred n))
isOne 1
`),
  ex('stlc', 'st-compose', 'Composition', `
let compose = \\f:Nat->Bool. \\g:Nat->Nat. \\x:Nat. f (g x)
let isTwo = compose (\\n:Nat. iszero n) (\\n:Nat. pred (pred n))
isTwo 2
`),
  ex('stlc', 'st-bad-arg', 'A wrong argument', `
let inc = \\n:Nat. succ n
inc true
`),
  ex('stlc', 'st-goes-wrong', 'Caught before it runs', `
-- Rejected by the checker. Run it anyway: the types are only
-- annotations, evaluation ignores them, and it gets stuck.
let applyToTrue = \\f:Nat->Nat. f true
applyToTrue (\\n:Nat. succ n)
`),
  ex('stlc', 'st-self', 'Self-application', `
-- Ω started with λx. x x. Which annotation could make it typable?
\\x:Nat->Nat. x x
`),
  ex('stlc', 'st-false-alarm', 'Still a false alarm', `
let choose = \\b:Bool. if b then 0 else false
choose true
`),
  ex('stlc', 'st-k', 'Types that look like logic', `
let k = \\x:Nat. \\y:Bool. x
let s = \\f:Nat->Bool->Nat. \\g:Nat->Bool. \\x:Nat. f x (g x)
s k (\\n:Nat. iszero n) 5
`),

  // ---------- chapter 4: STLC + data ----------
  ex('data', 'data-pairs', 'Pairs', `
-- A pair holds two values, possibly of different types.
let swap = \\p:Nat * Bool. (snd p, fst p)
let p = (succ 0, iszero 0)
swap p
`),
  ex('data', 'data-sums', 'Sums: one or the other', `
-- A predecessor that refuses 0 instead of returning 0.
-- Nat + Unit: either a number (inl) or "no answer" (inr).
let safePred = \\n:Nat.
  if iszero n then inr unit as Nat + Unit
  else inl (pred n) as Nat + Unit
let orElse = \\r:Nat + Unit. \\d:Nat.
  case r of inl n => n | inr u => d
orElse (safePred 0) 42
`),
  ex('data', 'data-records', 'Records', `
let origin = {x = 0, y = 0}
let right = \\p:{x: Nat, y: Nat}. {x = succ p.x, y = p.y}
(right (right origin)).x
`),
  ex('data', 'data-let', 'let', `
-- let x = t in u evaluates t once, then substitutes its value.
let x = pred 3 in
  let y = (x, iszero x) in
  if snd y then 0 else succ (fst y)
`),
  ex('data', 'data-fix', 'Recursion with fix', `
-- fix f unfolds to f (fix f): the function receives itself.
let plus = fix (\\plus:Nat->Nat->Nat. \\m:Nat. \\n:Nat.
  if iszero m then n else succ (plus (pred m) n))
let times = fix (\\times:Nat->Nat->Nat. \\m:Nat. \\n:Nat.
  if iszero m then 0 else plus n (times (pred m) n))
times 2 3
`),
  ex('data', 'data-loop', 'A term of every type', `
-- Well typed, of whatever type you put in the annotation,
-- and it runs forever.
fix (\\x:Nat. x)
`),
  ex('data', 'data-mix', 'All together', `
let p = (3, true)
let describe = \\s:Nat + Bool.
  case s of inl n => {small = iszero (pred (pred n)), n = n}
          | inr b => {small = b, n = 0}
(describe (inl (fst p) as Nat + Bool)).small
`),
  ex('data', 'data-stuck', 'Stuck, in new ways', `
-- Rejected by the checker. Run it: it gets stuck at fst 0.
let get = \\p:Nat * Nat. fst p
get 0
`),

  // ---------- chapter 5: normalization (STLC) ----------
  ex('stlc', 'nm-dup', 'Copying a redex', `
-- twice copies its argument, and the redex inside it.
let twice = \\f:Nat->Nat. \\x:Nat. f (f x)
twice (\\y:Nat. (\\z:Nat. z) y)
`),
  ex('stlc', 'nm-copy', 'Copying a big redex', `
-- The argument contains a redex of the same degree as the outer one.
-- Reduce the outer one first: three copies.
(\\f:Nat->Nat. \\x:Nat. f (f (f x))) ((\\g:Nat->Nat. g) (\\y:Nat. y))
`),
  ex('stlc', 'nm-four', 'Two to the two', `
-- Typed Church numerals: two, used at two different types.
let two1 = \\f:(Nat->Nat)->Nat->Nat. \\x:Nat->Nat. f (f x)
let two0 = \\g:Nat->Nat. \\y:Nat. g (g y)
two1 two0
`),
  ex('stlc', 'nm-tower', 'A tower of twos', `
-- 2^(2^2) = 16 applications of f, from three copies of two.
-- Each copy needs its own type: there is no polymorphism yet.
let two2 = \\f:((Nat->Nat)->Nat->Nat)->(Nat->Nat)->Nat->Nat. \\x:(Nat->Nat)->Nat->Nat. f (f x)
let two1 = \\f:(Nat->Nat)->Nat->Nat. \\x:Nat->Nat. f (f x)
let two0 = \\f:Nat->Nat. \\x:Nat. f (f x)
two2 two1 two0
`),
  ex('stlc', 'nm-growth', 'Growing before shrinking', `
-- Reducing the outer redex first makes three copies of the inner one.
(\\x:Nat->Nat. \\y:Nat. x (x (x y))) (\\z:Nat. (\\w:Nat. w) z)
`),
  ex('stlc', 'nm-constants', 'With constants', `
let step = \\n:Nat. if iszero n then succ n else pred n
(\\f:Nat->Nat. f (f (f 0))) step
`),
];

export const exampleById = (id: string) => EXAMPLES.find((e) => e.id === id);

/** Programs sorted by the safety grid of chapter 1. */
export const SAFETY_PROGRAMS = [
  'succ (pred 0)',
  'if iszero 0 then 1 else 2',
  'iszero (if false then 0 else 1)',
  'succ true',
  'if 1 then true else false',
  'pred (iszero 0)',
  'if true then 0 else false',
  'if iszero 0 then true else 0',
  'if false then succ true else 0',
  'iszero (if true then 0 else false)',
];

/** Judgments for the rule game of chapter 3: term and type. */
export const RULE_PUZZLES: { term: string; type: string }[] = [
  { term: 'succ (pred 0)', type: 'Nat' },
  { term: 'if iszero 0 then false else true', type: 'Bool' },
  { term: '\\x:Nat. succ x', type: 'Nat -> Nat' },
  { term: '(\\x:Nat. iszero x) 0', type: 'Bool' },
  { term: '\\f:Nat->Bool. \\x:Nat. f (succ x)', type: '(Nat -> Bool) -> Nat -> Bool' },
  { term: '\\f:Nat->Nat. \\x:Nat. f (f x)', type: '(Nat -> Nat) -> Nat -> Nat' },
  { term: '(\\x:Bool. x) 0', type: 'Bool' },
];
