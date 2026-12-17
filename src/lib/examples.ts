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

  // ---------- chapter 6: propositions as types ----------
  ex('logic', 'lg-swap', 'A ∧ B → B ∧ A', `
-- A proof is a program. This one swaps a pair.
-- A, B are propositions: any capitalized name is one.
\\p:A * B. (snd p, fst p)
`),
  ex('logic', 'lg-compose', 'Chaining implications', `
-- (A → B) → (B → C) → (A → C): function composition.
\\f:A -> B. \\g:B -> C. \\a:A. g (f a)
`),
  ex('logic', 'lg-or', 'A ∨ B → B ∨ A', `
-- Case analysis: a proof of A ∨ B is either a proof of A or a proof of B.
\\s:A + B. case s of inl a => inr a as B + A | inr b => inl b as B + A
`),
  ex('logic', 'lg-dn', 'A → ¬¬A', `
-- ¬A is A → ⊥. So ¬¬A is (A → ⊥) → ⊥.
-- Given a, and a refutation k of A, we get a contradiction.
\\a:A. \\k:~A. k a
`),
  ex('logic', 'lg-contra', 'Contraposition', `
-- (A → B) → (¬B → ¬A)
\\f:A -> B. \\nb:~B. \\a:A. nb (f a)
`),
  ex('logic', 'lg-exfalso', 'From a contradiction, anything', `
-- A and ¬A together give ⊥, and from ⊥ we get any B.
\\p:A * ~A. absurd (snd p (fst p)) as B
`),
  ex('logic', 'lg-lem-nn', 'Excluded middle, doubly negated', `
-- A ∨ ¬A cannot be proved. But it cannot be refuted either:
-- here is a proof of ¬¬(A ∨ ¬A).
\\k:~(A + ~A). k (inr (\\a:A. k (inl a as A + ~A)) as A + ~A)
`),
  ex('logic', 'lg-detour', 'A proof with a detour', `
-- Two lemmas, then a proof that uses them. Open the Normalize tab:
-- normalizing the proof inlines the lemmas and removes the detours.
-- (A lemma about A × B can't be reused for B × A: no polymorphism yet.)
let swap = \\p:A * B. (snd p, fst p)
let back = \\q:B * A. (snd q, fst q)
\\p:A * B. fst (back (swap p))
`),
  ex('logic', 'lg-case-detour', 'An introduction, then its elimination', `
-- inl, immediately taken apart by case: a detour.
\\a:A. \\f:A -> C. \\g:B -> C.
  case (inl a as A + B) of inl x => f x | inr y => g y
`),

  // ---------- chapter 7: classical logic and control ----------
  ex('control', 'cc-basic', 'Jumping out', `
-- k is "the rest of the computation": add one to the result.
-- Calling k 5 abandons the inner succ and jumps out with 5.
succ (callcc (\\k:Nat -> Nat. succ (k 5)))
`),
  ex('control', 'cc-unused', 'Not using k', `
-- If k is never called, callcc just returns its body's value.
succ (callcc (\\k:Nat -> Nat. succ 5))
`),
  ex('control', 'cc-exit', 'An early exit', `
-- A recursion that piles up succs, then gives up and calls ret.
-- Every pending succ is thrown away: the answer is 100, not 103.
let walk = \\ret:Nat -> Nat. fix (\\f:Nat -> Nat. \\n:Nat.
  if iszero n then ret 100 else succ (f (pred n)))
callcc (\\ret:Nat -> Nat. walk ret 3)
`),
  ex('control', 'cc-lem', 'Excluded middle, run', `
-- A proof of Nat ∨ ¬Nat. It first answers "¬Nat" (inr). When someone
-- uses that refutation on 42, it travels back and answers "Nat" (inl 42).
let lem = callcc (\\k:(Nat + ~Nat) -> Empty.
  inr (\\n:Nat. k (inl n as Nat + ~Nat)) as Nat + ~Nat)
case lem of inl n => n | inr refute => absurd (refute 42) as Nat
`),
  ex('control', 'cc-dne', 'Double negation elimination', `
-- From a proof of ¬¬Nat, get a Nat: run the proof with a continuation
-- that jumps out as soon as it is given a number.
let dne = \\nn:~~Nat. callcc (\\k:Nat -> Empty. absurd (nn k) as Nat)
dne (\\k:~Nat. k 42)
`),
  ex('control', 'cc-plain', 'No control at all', `
-- An ordinary program: the CPS transform still makes every continuation explicit.
(\\f:Nat -> Nat. \\x:Nat. f (f x)) (\\n:Nat. succ n) 0
`),
  ex('control', 'cc-peirce', "Peirce's law", `
-- The type of callcc, as a proposition.
\\f:(A -> B) -> A. callcc f
`),

  // ---------- chapter 8: ml (type inference) ----------
  ex('ml', 'ml-twice', 'Twice, without types', `
-- In chapter 3 this was \\f:Nat -> Nat. \\x:Nat. f (f x).
-- No annotations here: the type is inferred.
\\f x. f (f x)
`),
  ex('ml', 'ml-compose', 'Composition', `
\\f g x. f (g x)
`),
  ex('ml', 'ml-numbers', 'Numbers fix the types', `
-- iszero and succ say that x and y are numbers.
\\x y. if iszero x then y else succ y
`),
  ex('ml', 'ml-self', 'λx. x x', `
-- The function x is applied to itself: its type would contain itself.
\\x. x x
`),
  ex('ml', 'ml-clash', 'A clash', `
-- x is used as a boolean, then as a number.
\\x. if x then 0 else x
`),
  ex('ml', 'ml-sum', 'Sums', `
-- inl and inr need no annotation: the other side is inferred.
\\s. case s of inl n => succ n | inr b => if b then 1 else 0
`),
  ex('ml', 'ml-let', 'let-polymorphism', `
-- id is used at two types: Nat → Nat and Bool → Bool.
let id = \\x. x in (id 1, id true)
`),
  ex('ml', 'ml-lambda', 'λ is not let', `
-- The same program with a λ instead of let: rejected.
(\\id. (id 1, id true)) (\\x. x)
`),
  ex('ml', 'ml-defs', 'Polymorphic definitions', `
let id = \\x. x
let compose = \\f g x. f (g x)
let swap = \\p. (snd p, fst p)
compose swap swap (id 1, id true)
`),
  ex('ml', 'ml-lemma', 'One proof for every proposition', `
-- swap proves A ∧ B → B ∧ A for all A and B: a lemma, proved once,
-- used here at two different instances.
let swap = \\p. (snd p, fst p)
(swap (1, true), swap (unit, (0, false)))
`),
  ex('ml', 'ml-plus', 'Recursion', `
let plus = fix (\\plus m n. if iszero m then n else succ (plus (pred m) n))
plus 2 3
`),
  ex('ml', 'ml-blame', 'Where is the mistake?', `
-- x is a number on line 4 and a boolean on line 5.
-- Which line is wrong? The checker blames the second.
\\b x.
  let y = if b then x else 1 in
  (y, if x then 2 else 3)
`),
  ex('ml', 'ml-annot', 'Annotations are equations', `
-- 'a is an unknown, like the others: the annotation only says
-- that x and y have the same type.
\\(x y: 'a). if true then x else y
`),
  ex('ml', 'ml-explode', 'Exponential types', `
-- Each definition doubles the size of the type.
let d = \\x. (x, x)
let d2 = \\x. d (d x)
let d4 = \\x. d2 (d2 x)
d4
`),

  // ---------- chapter 9: System F ----------
  ex('systemf', 'sf-id', 'The polymorphic identity', `
-- One identity function for every type X. To use it, first give it a type.
let id = /\\X. \\x:X. x
(id [Nat] 3, id [Bool] true)
`),
  ex('systemf', 'sf-rank2', 'A polymorphic argument', `
-- Rejected in chapter 8: f is used at two types. Here f's type says
-- that it must work at every type.
let both = \\f:(forall X. X -> X). (f [Nat] 1, f [Bool] true)
both (/\\X. \\x:X. x)
`),
  ex('systemf', 'sf-twice', 'Twice, for every type', `
let twice = /\\X. \\f:X -> X. \\x:X. f (f x)
(twice [Nat] (\\n:Nat. succ n) 0, twice [Bool] (\\b:Bool. if b then false else true) true)
`),
  ex('systemf', 'sf-wrong', 'Forgetting the type argument', `
-- id is a type abstraction: it must be applied to a type before a value.
let id = /\\X. \\x:X. x
id 3
`),
  ex('systemf', 'sf-bool', 'Church booleans', `
-- A boolean chooses between two things, of any type X.
type CBool = forall X. X -> X -> X
let tru = /\\X. \\t:X. \\f:X. t
let fls = /\\X. \\t:X. \\f:X. f
let not = \\b:CBool. /\\X. \\t:X. \\f:X. b [X] f t
let and = \\a:CBool. \\b:CBool. a [CBool] b fls
let toBool = \\b:CBool. b [Bool] true false
toBool (and tru (not fls))
`),
  ex('systemf', 'sf-nat', 'Church numerals', `
-- n iterates a function n times, on any type X.
type CNat = forall X. (X -> X) -> X -> X
let zero = /\\X. \\s:X -> X. \\z:X. z
let csucc = \\n:CNat. /\\X. \\s:X -> X. \\z:X. s (n [X] s z)
let plus = \\m:CNat. \\n:CNat. /\\X. \\s:X -> X. \\z:X. m [X] s (n [X] s z)
let times = \\m:CNat. \\n:CNat. m [CNat] (plus n) zero
let exp = \\m:CNat. \\n:CNat. n [CNat] (times m) (csucc zero)
let toNat = \\n:CNat. n [Nat] (\\k:Nat. succ k) 0
let two = csucc (csucc zero)
let three = csucc two
toNat (exp two three)
`),
  ex('systemf', 'sf-pred', 'The predecessor', `
-- Iterate on pairs: (0, 0), (0, 1), (1, 2), …, (n-1, n). Keep the first.
type CNat = forall X. (X -> X) -> X -> X
let zero = /\\X. \\s:X -> X. \\z:X. z
let csucc = \\n:CNat. /\\X. \\s:X -> X. \\z:X. s (n [X] s z)
let cpred = \\n:CNat. fst (n [CNat * CNat] (\\p:CNat * CNat. (snd p, csucc (snd p))) (zero, zero))
let toNat = \\n:CNat. n [Nat] (\\k:Nat. succ k) 0
toNat (cpred (csucc (csucc (csucc zero))))
`),
  ex('systemf', 'sf-list', 'Lists', `
-- A list is its own fold: give it what to do with each element, and with the end.
type List = forall R. (Nat -> R -> R) -> R -> R
let nil = /\\R. \\c:Nat -> R -> R. \\n:R. n
let cons = \\h:Nat. \\t:List. /\\R. \\c:Nat -> R -> R. \\n:R. c h (t [R] c n)
let length = \\l:List. l [Nat] (\\h:Nat. \\k:Nat. succ k) 0
let isEmpty = \\l:List. l [Bool] (\\h:Nat. \\b:Bool. false) true
let incr = \\l:List. l [List] (\\h:Nat. \\t:List. cons (succ h) t) nil
let head = \\l:List. l [Nat] (\\h:Nat. \\k:Nat. h) 0
(length (cons 1 (cons 2 (cons 3 nil))), head (incr (cons 41 nil)))
`),
  ex('systemf', 'sf-self', 'Self-application', `
-- λx. x x has a type in System F: if x is polymorphic, it can be
-- instantiated at its own type.
let self = \\x:(forall X. X -> X). x [forall X. X -> X] x
self (/\\X. \\x:X. x)
`),
  ex('systemf', 'sf-ack', "Ackermann's function", `
-- Iterate at the type CNat -> CNat: a function that no simply typed
-- program can define. ack 2 2 = 7.
type CNat = forall X. (X -> X) -> X -> X
let zero = /\\X. \\s:X -> X. \\z:X. z
let csucc = \\n:CNat. /\\X. \\s:X -> X. \\z:X. s (n [X] s z)
let ack = \\m:CNat. m [CNat -> CNat] (\\f:CNat -> CNat. \\n:CNat. n [CNat] f (f (csucc zero))) csucc
let toNat = \\n:CNat. n [Nat] (\\k:Nat. succ k) 0
let two = csucc (csucc zero)
toNat (ack two two)
`),
  ex('systemf', 'sf-logic-id', 'A proof of ∀A. A → A', `
/\\A. \\a:A. a
`),
  ex('systemf', 'sf-logic-bot', 'Falsity is ∀X. X', `
-- ⊥ is "every proposition is true". From it, prove any A.
type False = forall X. X
/\\A. \\e:False. e [A]
`),
  ex('systemf', 'sf-logic-and', 'Conjunction without ∧', `
-- A ∧ B is "every C that follows from A and B holds".
-- This proves that ∧, defined this way, commutes.
/\\A B. \\p:(forall C. (A -> B -> C) -> C).
  p [forall C. (B -> A -> C) -> C] (\\a:A. \\b:B. /\\C. \\k:B -> A -> C. k b a)
`),
  ex('systemf', 'sf-logic-or', 'Disjunction without ∨', `
-- A ∨ B is "every C that follows from A and from B holds".
/\\A B. \\a:A. /\\C. \\l:A -> C. \\r:B -> C. l a
`),

  // ---------- chapter 10: parametricity ----------
  ex('systemf', 'pr-guess', 'Guess the function', `
-- What can a function of each of these types do?
-- The Inhabitants tab lists every term of each type.
type Id = forall X. X -> X
type Choose = forall X. X -> X -> X
type Swap = forall X Y. X * Y -> Y * X
type Apply = forall X Y. (X -> Y) -> X -> Y
type Cast = forall X Y. X -> Y
`),
  ex('systemf', 'pr-mine', 'Which one is it?', `
-- Three terms of type Choose. Each one behaves like one of
-- the inhabitants, whatever it computes on the way.
type Choose = forall X. X -> X -> X
let first = /\\X. \\x:X. \\y:X. x
let tricky = /\\X. \\x:X. \\y:X. snd ((\\z:X. y) x, fst (y, x))
let test = /\\X. \\x:X. \\y:X. if iszero (pred 1) then y else x
`),
  ex('systemf', 'pr-church', 'Church encodings are exact', `
-- The Church encodings of chapter 9: does each type contain
-- exactly the values it was meant to encode?
type CBool = forall X. X -> X -> X
type CNat = forall X. (X -> X) -> X -> X
type Tree = forall X. (X -> X -> X) -> X -> X
type Void = forall X. X
`),
  ex('systemf', 'pr-id', 'The identity', `
-- For every function h: h (id x) = id (h x).
let id = /\\X. \\x:X. x
`),
  ex('systemf', 'pr-swap', 'Swap', `
let swap = /\\X Y. \\p:X * Y. (snd p, fst p)
`),
  ex('systemf', 'pr-const', 'Ignoring the argument', `
-- A function of type ∀X. X → Nat can't look at its argument.
let size = /\\X. \\x:X. 3
`),
  ex('systemf', 'pr-twice', 'Twice', `
-- A Church numeral: its theorem has a hypothesis.
let twice = /\\X. \\f:X -> X. \\x:X. f (f x)
`),
  ex('systemf', 'pr-test', 'Testing a value', `
-- The test p decides which side x goes to: h moves x,
-- and the test is moved back along h.
let split = /\\X. \\p:X -> Bool. \\x:X.
  if p x then inl x as X + X else inr x as X + X
`),
  ex('systemf', 'pr-eq', 'Breaking parametricity', `
-- eq [T] a b compares two values of any type T, like
-- OCaml's (=). It is not part of System F.
let pick = /\\X. \\x:X. \\y:X. \\z:X. if eq [X] x y then z else x
pick [Nat] 2 2 7
`),
  ex('systemf', 'pr-eq-swap', 'A harmless comparison', `
-- This function uses eq, but its result doesn't depend on it.
let swap2 = /\\X. \\p:X * X. if eq [X] (fst p) (snd p) then p else (snd p, fst p)
swap2 [Nat] (1, 2)
`),
  ex('systemf', 'pr-eq-dict', 'Passing the comparison', `
-- Haskell's Eq a => a -> ...: the comparison is an argument.
-- The free theorem says how it must be moved along h.
let pick = /\\X. \\same:X -> X -> Bool. \\x:X. \\y:X. \\z:X.
  if same x y then z else x
pick [Nat] (eq [Nat]) 2 2 7
`),
  ex('systemf', 'pr-eq-choose', 'A comparison in disguise', `
-- Which of the two inhabitants of Choose is this?
type Choose = forall X. X -> X -> X
let same = /\\X. \\x:X. \\y:X. if eq [X] x y then x else y
`),
  // ---------- chapter 11: existential types ----------
  ex('systemf', 'ex-counter', 'A counter, abstractly', `
-- An abstract type of counters: some type X, hidden,
-- and three operations on it.
type Counter = exists X. {new: X, inc: X -> X, get: X -> Nat}

-- An implementation: a counter is a number. The package
-- holds the witness type Nat and the operations.
let counter = {*Nat, {new = 0, inc = \\n:Nat. succ n, get = \\n:Nat. n}} as Counter

-- A client opens the package. C is a new type: all the client
-- knows about it is that c.new, c.inc and c.get work on it.
let {C, c} = counter in c.get (c.inc (c.inc c.new))
`),
  ex('systemf', 'ex-hide', 'Breaking in', `
type Counter = exists X. {new: X, inc: X -> X, get: X -> Nat}
let counter = {*Nat, {new = 0, inc = \\n:Nat. succ n, get = \\n:Nat. n}} as Counter

-- C is not Nat, even though the implementation uses Nat:
-- a client can't do arithmetic on counters.
let cheat = let {C, c} = counter in c.get (succ c.new)

-- Nor can C leave the let: the result's type can't mention it.
let leak = let {C, c} = counter in c.new

-- Only the package's operations can make or use a C.
let ok = let {C, c} = counter in c.get (c.inc c.new)
ok
`),
  ex('systemf', 'ex-two', 'Three counters', `
type Counter = exists X. {new: X, inc: X -> X, get: X -> Nat}
type CNat = forall X. (X -> X) -> X -> X

-- A counter is a number.
let nat = {*Nat, {new = 0, inc = \\n:Nat. succ n, get = \\n:Nat. n}} as Counter

-- A counter is a number, plus one.
let offset = {*Nat, {new = 1, inc = \\n:Nat. succ n, get = \\n:Nat. pred n}} as Counter

-- A counter is a Church numeral (chapter 9).
let church = {*CNat, {
    new = /\\X. \\f:X -> X. \\x:X. x,
    inc = \\n:CNat. /\\X. \\f:X -> X. \\x:X. f (n [X] f x),
    get = \\n:CNat. n [Nat] (\\k:Nat. succ k) 0}} as Counter
`),
  ex('systemf', 'ex-capped', 'A counter that stops', `
type Counter = exists X. {new: X, inc: X -> X, get: X -> Nat}

let nat = {*Nat, {new = 0, inc = \\n:Nat. succ n, get = \\n:Nat. n}} as Counter

-- Stops counting at 3.
let capped = {*Nat, {
    new = 0,
    inc = \\n:Nat. if iszero (pred (pred n)) then succ n else n,
    get = \\n:Nat. n}} as Counter
`),
  ex('systemf', 'ex-sets', 'Sets of numbers', `
type NatSet = exists S. {empty: S, insert: Nat -> S -> S, union: S -> S -> S, member: Nat -> S -> Bool}
type List = forall R. (Nat -> R -> R) -> R -> R

-- A set is its membership test. (eq [Nat] compares two numbers.)
let fnset = {*Nat -> Bool, {
    empty = \\n:Nat. false,
    insert = \\n:Nat. \\s:Nat -> Bool. \\m:Nat. if eq [Nat] m n then true else s m,
    union = \\s:Nat -> Bool. \\t:Nat -> Bool. \\m:Nat. if s m then true else t m,
    member = \\n:Nat. \\s:Nat -> Bool. s n}} as NatSet

-- A set is the list of its elements, as a Church list.
let listset = {*List, {
    empty = /\\R. \\c:Nat -> R -> R. \\z:R. z,
    insert = \\x:Nat. \\l:List. /\\R. \\c:Nat -> R -> R. \\z:R. c x (l [R] c z),
    union = \\l:List. \\k:List. /\\R. \\c:Nat -> R -> R. \\z:R. l [R] c (k [R] c z),
    member = \\x:Nat. \\l:List. l [Bool] (\\y:Nat. \\b:Bool. if eq [Nat] x y then true else b) false}} as NatSet

-- A set remembers the last element inserted, if any.
let lastset = {*Unit + Nat, {
    empty = inl unit as Unit + Nat,
    insert = \\n:Nat. \\s:Unit + Nat. inr n as Unit + Nat,
    union = \\s:Unit + Nat. \\t:Unit + Nat. case t of inl u => s | inr m => t,
    member = \\n:Nat. \\s:Unit + Nat. case s of inl u => false | inr m => eq [Nat] n m}} as NatSet
`),
  ex('systemf', 'ex-objects', 'Objects', `
-- An object: a hidden state, and methods that use it.
type Obj = exists X. {state: X, step: X -> X, show: X -> Nat}

-- A counter, and a light that is on or off: two representations.
let counter = {*Nat, {state = 0, step = \\n:Nat. succ n, show = \\n:Nat. n}} as Obj
let light = {*Bool, {
    state = false,
    step = \\b:Bool. if b then false else true,
    show = \\b:Bool. if b then 1 else 0}} as Obj

-- Calling a method: open the object, update its state, and pack it again.
let step = \\o:Obj. let {X, r} = o in
  {*X, {state = r.step r.state, step = r.step, show = r.show}} as Obj
let show = \\o:Obj. let {X, r} = o in r.show r.state

-- Objects with different representations have the same type.
let objs = (counter, light)
let both = \\f:Obj -> Obj. \\p:Obj * Obj. (f (fst p), f (snd p))
let after3 = both step (both step (both step objs))
(show (fst after3), show (snd after3))
`),
  ex('systemf', 'ex-encode', '∃ from ∀', `
type Counter = exists X. {new: X, inc: X -> X, get: X -> Nat}

let counter = {*Nat, {new = 0, inc = \\n:Nat. succ n, get = \\n:Nat. n}} as Counter

-- A client that works with any implementation of Counter.
let twice = \\p:Counter. let {C, c} = p in c.get (c.inc (c.inc c.new))

twice counter
`),
  ex('systemf', 'ex-closure', 'Closures', `
-- A function, as a compiler sees it: code, and an environment
-- whose type is hidden. Different environments, same type.
type Closure = exists E. E * (E -> Nat -> Nat)

let addIf = \\b:Bool. {*Bool, (b, \\e:Bool. \\n:Nat. if e then succ n else n)} as Closure
let addTwo = {*Nat * Nat, ((1, 1), \\e:Nat * Nat. \\n:Nat. if iszero (fst e) then n else succ (succ n))} as Closure

-- Calling a closure: pass it its own environment.
let call = \\f:Closure. \\n:Nat. let {E, p} = f in (snd p) (fst p) n
(call (addIf true) 5, call addTwo 5)
`),

  // ---------- chapter 12: type operators and kinds ----------
  ex('fomega', 'ko-list', 'Lists of anything', `
-- In System F, a list type had to be written out for each type
-- of elements. List is a function from types to types:
-- List Nat is the type of lists of numbers.
type List A = forall R. (A -> R -> R) -> R -> R

let nil = /\\A. /\\R. \\c:A -> R -> R. \\n:R. n
let cons = /\\A. \\x:A. \\l:List A. /\\R. \\c:A -> R -> R. \\n:R. c x (l [R] c n)
let length = /\\A. \\l:List A. l [Nat] (\\x:A. \\r:Nat. succ r) 0

let nums = cons [Nat] 1 (cons [Nat] 2 (cons [Nat] 3 (nil [Nat])))
let bools = cons [Bool] true (nil [Bool])
(length [Nat] nums, length [Bool] bools)
`),
  ex('fomega', 'ko-equiv', 'Are these the same type?', `
type Pair A B = forall R. (A -> B -> R) -> R

let pair = /\\A B. \\a:A. \\b:B. /\\R. \\k:A -> B -> R. k a b
let first = /\\A B. \\p:Pair A B. p [A] (\\a:A. \\b:B. a)

-- The pair has type ∀R. (Nat → Bool → R) → R, and first expects
-- a Pair Nat Bool. The checker must compute to see they're equal.
first [Nat] [Bool] (pair [Nat] [Bool] 1 true)
`),
  ex('fomega', 'ko-kinds', 'Nonsense types', `
type List A = forall R. (A -> R -> R) -> R -> R
type Pair A B = forall R. (A -> B -> R) -> R

-- Some applications make sense, some don't.
type Good = Pair (List Nat) Bool
type Bad = Nat Bool
type Worse = List List
type Half = Pair Nat

-- A variable's type must be a type of values, of kind *.
let f = \\x:List. x
let g = \\x:Half. x
`),
  ex('fomega', 'ko-omega', 'A type that runs forever', `
-- The type-level twin of Ω, from chapter 2. If the checker
-- accepted it, normalizing it would never stop.
type Omega = (\\X. X X) (\\X. X X)

-- Give X a kind of functions: then X X needs X :: * ⇒ *
-- and X :: *, both at once.
type Omega2 = \\X :: * -> *. X X
`),
  ex('fomega', 'ko-compute', 'Computing with types', `
type Square A = A * A
-- Twice takes a type operator, and applies it twice.
type Twice (F :: * -> *) A = F (F A)
type Four = Twice Square Nat

let quad = ((1, 2), (3, 4))
let third = \\q:Four. fst (snd q)
third quad
`),
  ex('fomega', 'ko-functor', 'Functors', `
type List A = forall R. (A -> R -> R) -> R -> R
type Maybe A = forall R. R -> (A -> R) -> R

-- A functor for F: a way to map a function over an F A.
type Functor (F :: * -> *) = {map: forall A B. (A -> B) -> F A -> F B}

let listF = {map = /\\A B. \\f:A -> B. \\l:List A.
  /\\R. \\c:B -> R -> R. \\n:R. l [R] (\\x:A. \\r:R. c (f x) r) n}
let maybeF = {map = /\\A B. \\f:A -> B. \\m:Maybe A.
  /\\R. \\n:R. \\j:B -> R. m [R] n (\\x:A. j (f x))}

-- Written once, for every functor: F is a type operator.
let incAll = /\\(F :: * -> *). \\fun:Functor F. \\x:F Nat.
  fun.map [Nat] [Nat] (\\n:Nat. succ n) x

let nums = /\\R. \\c:Nat -> R -> R. \\n:R. c 1 (c 2 n)
let answer = /\\R. \\n:R. \\j:Nat -> R. j 41
let head = \\l:List Nat. l [Nat] (\\x:Nat. \\r:Nat. x) 0
let get = \\m:Maybe Nat. m [Nat] 0 (\\x:Nat. x)
(head (incAll [List] listF nums), get (incAll [Maybe] maybeF answer))
`),
  ex('fomega', 'ko-stack', 'An abstract type operator', `
type List A = forall R. (A -> R -> R) -> R -> R

-- A module of stacks, for elements of any type.
-- The type operator S is abstract.
type Stack = exists (S :: * -> *).
  {empty: forall A. S A, push: forall A. A -> S A -> S A, top: forall A. A -> S A -> A}

-- Stacks as lists.
let listStack = {*List, {
    empty = /\\A. /\\R. \\c:A -> R -> R. \\n:R. n,
    push = /\\A. \\x:A. \\s:List A. /\\R. \\c:A -> R -> R. \\n:R. c x (s [R] c n),
    top = /\\A. \\d:A. \\s:List A. s [A] (\\x:A. \\r:A. x) d}} as Stack

-- Stacks that only remember their top. The witness is λA. Unit + A.
let topOnly = {*\\A. Unit + A, {
    empty = /\\A. inl unit as Unit + A,
    push = /\\A. \\x:A. \\s:Unit + A. inr x as Unit + A,
    top = /\\A. \\d:A. \\s:Unit + A. case s of inl u => d | inr x => x}} as Stack

let use = \\st:Stack. let {S, s} = st in
  s.top [Nat] 0 (s.push [Nat] 2 (s.push [Nat] 1 (s.empty [Nat])))
(use listStack, use topOnly)
`),
  ex('fomega', 'ko-leibniz', 'Equality of types', `
-- A equals B if every property P of A is also a property of B.
type Eq A B = forall (P :: * -> *). P A -> P B

-- Every type is equal to itself.
let refl = /\\A. /\\(P :: * -> *). \\x:P A. x

-- If A equals B, a value of type A can be used as a B:
-- choose the property P = λX. X.
let cast = /\\A B. \\e:Eq A B. e [\\X. X]

-- Equality is symmetric: choose P = λX. Eq X A.
let sym = /\\A B. \\e:Eq A B. e [\\X. Eq X A] (refl [A])

cast [Nat] [Nat] (sym [Nat] [Nat] (refl [Nat])) 5
`),
  // chapter 27: a monad, in Fω
  ex('fomega', 'eff-state', 'A monad of state (chapter 27)', `
-- A computation that reads and writes a counter of type S:
-- it takes the counter, and returns a result and the new counter.
type State S A = S -> A * S

-- A monad for M: return a value, and run one computation, then the next.
type Monad (M :: * -> *) = {ret: forall A. A -> M A, bind: forall A B. M A -> (A -> M B) -> M B}

let stateM = {
  ret = /\\A. \\a:A. \\s:Nat. (a, s),
  bind = /\\A B. \\m:State Nat A. \\k:A -> State Nat B. \\s:Nat.
    let r = m s in k (fst r) (snd r)}

-- The two operations of the effect: read the counter, and replace it.
let get = \\s:Nat. (s, s)
let put = \\n:Nat. \\s:Nat. (unit, n)

-- Return a fresh number, and add one to the counter.
let fresh = stateM.bind [Nat] [Nat] get (\\n:Nat.
  stateM.bind [Unit] [Nat] (put (succ n)) (\\u:Unit. stateM.ret [Nat] n))

-- Two fresh numbers, starting from 5.
let two = stateM.bind [Nat] [Nat * Nat] fresh (\\a:Nat.
  stateM.bind [Nat] [Nat * Nat] fresh (\\b:Nat. stateM.ret [Nat * Nat] (a, b)))
two 5
`),

  // ---------- chapter 13: subtyping ----------
  // (an example whose id contains "-bad" is meant to be rejected by the type checker)
  ex('sub', 'sb-points', 'Points with more fields', `
-- getx only needs an x. With subsumption, it accepts
-- any record that has one, whatever else it has.
let getx = \\p:{x: Nat}. p.x
let point = {x = 1, y = 2}
let pixel = {x = 3, y = 4, on = true}
getx pixel
`),
  ex('sub', 'sb-depth', 'Fields with more fields', `
-- Depth: a field can have a subtype of the field's type.
-- Permutation: the order of the fields doesn't matter.
let start = \\seg:{from: {x: Nat}}. seg.from.x
start {to = {x = 9, y = 9}, from = {x = 1, y = 2}}
`),
  ex('sub', 'sb-arrow', 'Functions as arguments', `
type Point = {x: Nat, y: Nat}
-- measure needs a function that can take points.
let measure = \\f:Point -> Nat. f {x = 3, y = 4}
-- getx takes anything with an x: it asks for less, so it will do.
let getx = \\p:{x: Nat}. p.x
measure getx
`),
  ex('sub', 'sb-arrow-bad', 'Asking for too much', `
-- measure promises to pass records with an x, and nothing else.
let measure = \\f:{x: Nat} -> Nat. f {x = 3}
-- gety needs a y: it can't be used where any {x: Nat} may come.
let gety = \\p:{x: Nat, y: Nat}. p.y
measure gety
`),
  ex('sub', 'sb-join', 'Two branches, one type', `
-- The if has the join of its branches' types: the fields both have.
let p = if iszero 0 then {x = 1, y = 2} else {x = 3, on = true}

-- For functions, the join takes the meet of the arguments:
-- the result must accept what both branches accept.
let f = if iszero 1 then (\\a:{x: Nat}. a.x) else (\\b:{y: Nat}. b.y)
f {x = p.x, y = 5}
`),
  ex('sub', 'sb-top', 'Top', `
-- Every type is a subtype of Top. A list of anything:
-- but a value of type Top can't be used for anything.
let things = {first = 0, second = true, third = \\x:Nat. x}
let forget = \\t:{first: Top, second: Top}. t
forget things
`),
  ex('sub', 'sb-counter', 'A counter in a cell', `
-- ref allocates a cell, ! reads it, := writes it.
-- Use the Run tab and watch the store μ.
let counter = \\u:Unit.
  let c = ref 0 in
  {inc = \\u:Unit. c := succ !c, get = \\u:Unit. !c}

let o = counter unit in
  let a = o.inc unit in
  let b = o.inc unit in
  o.get unit
`),
  ex('sub', 'sb-alias', 'Two names, one cell', `
-- r and s are aliases: two names for the same location.
-- Writing through one changes what the other reads.
let r = ref {x = 1, y = 2} in
  let s = r in
  let u = s := {x = 5, y = 6} in
  (!r).x
`),
  ex('sub', 'sb-ref-bad', 'A cell of points is not a cell of {x: Nat}', `
-- References are invariant: Ref S <: Ref T only when S and T are
-- subtypes of each other. Otherwise, writing through s could store
-- a record without y in a cell that r promises has one.
let r = ref {x = 1, y = 2} in
  let s = r as Ref {x: Nat} in
  s
`),
  ex('sub', 'sb-getset-bad', 'A cell as a getter and a setter', `
type Pt = {x: Nat, y: Nat}
-- A cell is a getter and a setter. The type of what it holds
-- appears on the right of an arrow (get) and on the left (set).
let cell = \\r:Ref Pt. {get = \\u:Unit. !r, set = \\p:Pt. r := p}

-- Reading only: the getter's result can be seen at a supertype.
let reader = \\r:Ref Pt. cell r as {get: Unit -> {x: Nat}}
-- Writing only: the setter's argument can be seen at a subtype.
let writer = \\r:Ref Pt. cell r as {set: {x: Nat, y: Nat, z: Bool} -> Unit}
-- Both: neither works. Pt is invariant in this type.
let both = \\r:Ref Pt. cell r as {get: Unit -> {x: Nat}, set: {x: Nat} -> Unit}
`),
  ex('sub', 'sb-bounded', 'Keeping the extra fields', `
-- Subsumption forgets: id's result is only a {x: Nat}.
let id = \\p:{x: Nat}. p
-- A bound keeps them: X is any subtype of {x: Nat}, and the result is an X.
let idb = /\\X <: {x: Nat}. \\p:X. p
-- The body can still use p.x, since X <: {x: Nat}.
let bump = /\\X <: {x: Nat}. \\p:X. {old = p, x = succ p.x}

let pt = {x = 1, y = true}
{a = (idb [{x: Nat, y: Bool}] pt).y, b = (bump [{x: Nat, y: Bool}] pt).old.y}
`),
  ex('sub', 'sb-ghelli', 'A question with no answer', `
-- ¬S is written forall Z <: S. Z, and T = ∀X0. ¬(∀X1 <: X0. ¬X1):
type T = forall X0. forall W <: (forall X1 <: X0. forall Z <: X1. Z). W

-- In the Subtyping tab, ask whether
--   forall X0 <: T. X0  <:  forall X0 <: T. forall X1 <: X0. forall Z <: X1. Z
-- with the kernel rule, then with the full rule.
let nothing = unit
`),

  // ---------- chapter 14: recursive types ----------
  ex('rec', 'rc-list', 'Lists of numbers', `
-- A list is empty, or a number and a list: NatList = Unit + Nat × NatList.
-- μ turns that equation into a type.
type NatList = mu L. Unit + Nat * L

-- fold packs a value of the unfolding into a NatList
let nil = fold (inl unit as Unit + Nat * NatList) as NatList
let cons = \\n:Nat. \\l:NatList. fold (inr (n, l) as Unit + Nat * NatList) as NatList

let plus = fix (\\plus:Nat -> Nat -> Nat. \\m:Nat. \\n:Nat.
  if iszero m then n else succ (plus (pred m) n))

-- unfold opens a list, to see which side of the sum it is
let sum = fix (\\sum:NatList -> Nat. \\l:NatList.
  case unfold l of
    inl u => 0
  | inr p => plus (fst p) (sum (snd p)))

sum (cons 1 (cons 2 (cons 3 nil)))
`),
  ex('rec', 'rc-tree', 'Binary trees', `
-- A tree is a leaf with a number, or a node with two trees.
type Tree = mu T. Nat + T * T

let leaf = \\n:Nat. fold (inl n as Nat + Tree * Tree) as Tree
let node = \\l:Tree. \\r:Tree. fold (inr (l, r) as Nat + Tree * Tree) as Tree

let plus = fix (\\plus:Nat -> Nat -> Nat. \\m:Nat. \\n:Nat.
  if iszero m then n else succ (plus (pred m) n))

let total = fix (\\total:Tree -> Nat. \\t:Tree.
  case unfold t of
    inl n => n
  | inr p => plus (total (fst p)) (total (snd p)))

total (node (leaf 1) (node (leaf 2) (leaf 3)))
`),
  ex('rec', 'rc-stream', 'Streams: lists that never end', `
-- A stream is a function that waits for unit, then gives
-- a number and the rest of the stream. Nothing is computed
-- until it is asked for, so the stream can be infinite.
type Stream = mu S. Unit -> Nat * S

let hd = \\s:Stream. fst (unfold s unit)
let tl = \\s:Stream. snd (unfold s unit)

-- n, n+1, n+2, …
let from = fix (\\from:Nat -> Stream. \\n:Nat.
  fold (\\u:Unit. (n, from (succ n))) as Stream)

let nth = fix (\\nth:Nat -> Stream -> Nat. \\k:Nat. \\s:Stream.
  if iszero k then hd s else nth (pred k) (tl s))

nth 3 (from 5)
`),
  ex('rec', 'rc-counter', 'Objects are recursive', `
-- The type of an object mentions itself: inc returns
-- another counter. (Purely functional: nothing is updated,
-- inc builds a new object.)
type Counter = mu C. {get: Nat, inc: Unit -> C}

let make = fix (\\make:Nat -> Counter. \\n:Nat.
  fold {get = n, inc = \\u:Unit. make (succ n)} as Counter)

let inc = \\c:Counter. (unfold c).inc unit
let get = \\c:Counter. (unfold c).get

get (inc (inc (inc (make 0))))
`),
  ex('rec', 'rc-list-equi', 'Lists without fold and unfold', `
-- With equi-recursive types, NatList and its unfolding
-- Unit + Nat × NatList are the same type: no fold, no unfold.
-- Switch to iso-recursive types to see what that costs.
type NatList = mu L. Unit + Nat * L

let nil = inl unit as NatList
let cons = \\n:Nat. \\l:NatList. inr (n, l) as NatList

let length = fix (\\length:NatList -> Nat. \\l:NatList.
  case l of
    inl u => 0
  | inr p => succ (length (snd p)))

length (cons 7 (cons 8 (cons 9 nil)))
`),
  ex('rec', 'rc-hungry-equi', 'Two ways to write one type', `
-- A hungry function takes a number and returns a hungry function.
-- Hungry and Hungry2 are written differently, but both unfold to
-- the same infinite type, Nat → Nat → Nat → …
type Hungry = mu H. Nat -> H
type Hungry2 = mu H. Nat -> Nat -> H

let f = fix (\\f:Hungry. \\n:Nat. f)
let feed = \\g:Hungry2. g 1 2 3

-- Equi-recursive: is Nat → Hungry the same type as Hungry2?
-- See the Equivalence tab.
feed f
`),
  ex('rec', 'rc-omega', 'The untyped λ-calculus, typed', `
-- A value of type D is a function from D to D:
-- so a term of type D can be applied to itself.
type D = mu X. X -> X

-- self-application, λx. x x
let sa = \\x:D. (unfold x) x

-- Ω = (λx. x x) (λx. x x): well typed, and it runs forever
sa (fold sa as D)
`),
  ex('rec', 'rc-fix', 'Recursion without fix', `
-- The STLC can't type the Y combinator: it applies x to itself.
-- With A = μX. X → Nat → Nat, x : A can be applied to itself.
-- This is the call-by-value version, Z: the λn delays the
-- self-application until the function is called.
type A = mu X. X -> Nat -> Nat

let z = \\f:(Nat -> Nat) -> Nat -> Nat.
  (\\x:A. f (\\n:Nat. (unfold x) x n))
    (fold (\\x:A. f (\\n:Nat. (unfold x) x n)) as A)

-- no fix anywhere below
let plus = \\m:Nat. z (\\self:Nat -> Nat. \\n:Nat.
  if iszero n then m else succ (self (pred n)))
let sumto = z (\\self:Nat -> Nat. \\n:Nat.
  if iszero n then 0 else plus n (self (pred n)))

sumto 4
`),
  ex('rec', 'rc-loop-bad', 'A μ that names nothing', `
-- μX. X unfolds to μX. X, and again, forever: it never reaches
-- a constructor, so no value has this type. It is not contractive.
type Loop = mu X. X

let f = \\x:Loop. x
`),

  // ---------- chapter 15: bidirectional type checking ----------
  ex('bidi', 'bd-twice', 'Signatures push types in', `
-- The signatures are the only annotations: the checker pushes
-- each one into its λs, which then need none of their own.
let twice : (Nat -> Nat) -> Nat -> Nat = \\f. \\x. f (f x)

let plus : Nat -> Nat -> Nat = fix (\\plus. \\m. \\n.
  if iszero m then n else succ (plus (pred m) n))

-- the argument of twice is checked against Nat -> Nat
twice (\\n. plus n 3) 1
`),
  ex('bidi', 'bd-chapter4', 'A program from chapter 4', `
-- Written for the checker of chapter 4: every λ is annotated.
-- Which annotations does a bidirectional checker need?
let twice = \\f:Nat -> Nat. \\x:Nat. f (f x)
let compose = \\f:Nat -> Nat. \\g:Nat -> Nat. \\x:Nat. f (g x)

twice (compose (\\n:Nat. succ n) (\\n:Nat. succ (succ n))) 0
`),
  ex('bidi', 'bd-redex-bad', 'A λ applied on the spot', `
-- The function of an application must synthesize its type,
-- and a λ without an annotation can't.
(\\x. succ x) 41
`),
  ex('bidi', 'bd-ascribe', 'One ascription, two λs', `
-- An ascription (t : T) says the type of t. Here it is a
-- function type, which tells both λs their parameter's type.
(\\f. f 0 : (Nat -> Bool) -> Bool) (\\n. iszero n)
`),
  ex('bidi', 'bd-sums', 'Sums without "as"', `
-- inl and inr need no "as" here: the signature says which
-- sum they build, and case passes it on to its branches.
let half : Nat -> Unit + Nat = fix (\\half. \\n.
  if iszero n then inr 0
  else if iszero (pred n) then inl unit
  else case half (pred (pred n)) of
    inl u => inl u
  | inr m => inr (succ m))

case half 10 of
    inl u => 0
  | inr m => m
`),
  ex('bidi', 'bd-records', 'Records and pairs', `
type Point = {x: Nat, y: Nat}

let swap : Point -> Point = \\p. {x = p.y, y = p.x}
let test : Point -> Nat * Bool = \\p. (p.x, iszero p.y)

-- the record is checked against Point, the argument type of swap
test (swap {x = 1, y = 0})
`),
  ex('bidi', 'bd-error-bad', 'Errors where they are', `
-- The signature says the result is a Nat, so each branch of the
-- if is checked against Nat: the error is reported at true itself.
let pick : Nat -> Nat -> Nat = \\x. \\y.
  if iszero x then y else true
`),
  ex('bidi', 'bd-gradual', 'The unknown type ?', `
-- x : ? can be used as anything: the checker trusts it, and the
-- elaborated program checks at run time what it couldn't check.
let inc = \\x:?. succ x
let neg = \\b:?. if b then false else true

(inc 41, neg true)
`),
  ex('bidi', 'bd-blame', 'Blame', `
-- Fine for the checker: true is a Bool, which is consistent with ?.
-- At run time, the cast of x to Nat finds a Bool, and fails.
let inc = \\x:?. succ x

inc true
`),
  ex('bidi', 'bd-wrap', 'Functions through ?', `
-- f : ? is called as a function: the checker casts it to ? → ?,
-- and the call casts the argument in and the result out.
let apply : ? -> Nat -> Nat = \\f. \\n. f n

apply (\\n:Nat. succ (succ n)) 3
`),
];

/** Chapter 16 onwards: programs of the dependently typed levels, where terms and types share one syntax. */
export interface DepExample {
  id: string; title: string; level: 'pi'; source: string;
  /** The corner of the λ-cube it is checked in (chapter 17): λP unless said otherwise. */
  corner?: string;
}
const dex = (id: string, title: string, source: string, corner?: string): DepExample => ({ id, title, level: 'pi', source: source.trim() + '\n', ...(corner ? { corner } : {}) });
const coc = (id: string, title: string, source: string) => dex(id, title, source, 'λC');
const lf = (id: string, title: string, source: string) => dex(id, title, source, 'LF');

const VEC = `-- Vec n: n numbers in a row. A type computed from a number, by recursion:
-- Vec 0 is Unit, and Vec (succ k) is Nat * Vec k.
let Vec (n : Nat) : Type =
  natrec n of 0 => Unit | succ k, V => Nat * V`;
const NAT_SIG = `-- Syntax: the natural numbers, with nothing built in.
postulate nat : Type
postulate z : nat
postulate s : nat -> nat`;
const STLC_SYNTAX = `-- The types of the simply typed λ-calculus: nat, and arrows.
postulate tp : Type
postulate nat : tp
postulate arr : tp -> tp -> tp

-- Its terms. A λ takes the type of its variable, and its body as
-- an LF function: higher-order abstract syntax.
postulate tm : Type
postulate z : tm
postulate s : tm -> tm
postulate lam : tp -> (tm -> tm) -> tm
postulate app : tm -> tm -> tm`;
const STLC_TYPING = `-- The typing judgment e : t, and one constant per rule.
postulate Of : tm -> tp -> Type
postulate ofZ : Of z nat
postulate ofS : (e : tm) -> Of e nat -> Of (s e) nat
postulate ofLam : (t1 t2 : tp) -> (e : tm -> tm)
  -> ((x : tm) -> Of x t1 -> Of (e x) t2)
  -> Of (lam t1 e) (arr t1 t2)
postulate ofApp : (t1 t2 : tp) -> (e1 e2 : tm)
  -> Of e1 (arr t1 t2) -> Of e2 t1
  -> Of (app e1 e2) t2`;
const STLC_STEP = `-- Reduction, one step at a time (full β, call by name).
postulate Step : tm -> tm -> Type
postulate stepBeta : (t : tp) -> (e : tm -> tm) -> (v : tm)
  -> Step (app (lam t e) v) (e v)
postulate stepApp : (e1 e1' e2 : tm) -> Step e1 e1'
  -> Step (app e1 e2) (app e1' e2)
postulate stepS : (e e' : tm) -> Step e e' -> Step (s e) (s e')`;
const PRES_HEAD = `-- Preservation, as a relation between a step, a typing of the term
-- before, and a typing of the term after. One constant per case.
postulate Pres : (e e' : tm) -> (t : tp) -> Step e e' -> Of e t -> Of e' t -> Type`;
const PRES_CASES = `-- e1 steps: by induction (the premise Pres …), e1' has the same type.
postulate presApp : (t1 t2 : tp) -> (e1 e1' e2 : tm) -> (st : Step e1 e1')
  -> (d1 : Of e1 (arr t1 t2)) -> (d2 : Of e2 t1) -> (d1' : Of e1' (arr t1 t2))
  -> Pres e1 e1' (arr t1 t2) st d1 d1'
  -> Pres (app e1 e2) (app e1' e2) t2 (stepApp e1 e1' e2 st) (ofApp t1 t2 e1 e2 d1 d2) (ofApp t1 t2 e1' e2 d1' d2)

-- Under succ: the same, one level down.
postulate presS : (e e' : tm) -> (st : Step e e') -> (d : Of e nat) -> (d' : Of e' nat)
  -> Pres e e' nat st d d'
  -> Pres (s e) (s e') nat (stepS e e' st) (ofS e d) (ofS e' d')`;
const PLUS = `let plus (m n : Nat) : Nat =
  natrec m of 0 => n | succ k, r => succ r`;

const N_DECL = `data N : Type where
  | zero : N
  | suc : (n : N) -> N`;
const PLUS_N = `let plus (m n : N) : N =
  elimN (\\m. N) n (\\k r. suc r) m`;
const EQ_N = `-- EqN m n: the proposition "m equals n", a type computed from two
-- numbers. Its motive returns types: large elimination.
let EqN (m : N) : N -> Type =
  elimN (\\m. N -> Type)
    (\\n. elimN (\\n. Type) Unit (\\k r. Empty) n)
    (\\k r n. elimN (\\n. Type) Empty (\\j s. r j) n)
    m`;
const LIST_DECL = `data List (A : Type) : Type where
  | nil : List A
  | cons : (x : A) -> (xs : List A) -> List A`;
const VEC_DECL = `data Vec (A : Type) : Nat -> Type where
  | vnil : Vec A 0
  | vcons : (n : Nat) -> (x : A) -> (xs : Vec A n) -> Vec A (succ n)`;

const EQ_DECL = `-- Eq A x y: the proposition "x equals y", for x and y of any type A.
-- x is a parameter, y is an index, and refl is the only constructor.
data Eq (A : Type) (x : A) : (y : A) -> Type where
  | refl : Eq A x x`;
const J_SYM = `let sym (A : Type) (x y : A) (e : Eq A x y) : Eq A y x =
  elimEq A x (\\y e. Eq A y x) (refl A x) y e`;
const J_TRANS = `let trans (A : Type) (x y z : A) (p : Eq A x y) (q : Eq A y z) : Eq A x z =
  elimEq A y (\\z q. Eq A x z) p z q`;
const J_CONG = `let cong (A B : Type) (f : A -> B) (x y : A) (e : Eq A x y) : Eq B (f x) (f y) =
  elimEq A x (\\y e. Eq B (f x) (f y)) (refl B (f x)) y e`;
const J_TRANSPORT = `let transport (A : Type) (P : A -> Type) (x y : A) (e : Eq A x y) (p : P x) : P y =
  elimEq A x (\\y e. P y) p y e`;
const IND = `let ind (P : Nat -> Type) (z : P 0) (s : (k : Nat) -> P k -> P (succ k)) (n : Nat) : P n =
  natrec n of 0 => z | succ k, r => s k r`;
const PLUS_ZERO = `let plusZero (n : Nat) : Eq Nat (plus n 0) n =
  ind (\\n. Eq Nat (plus n 0) n) (refl Nat 0)
    (\\k r. cong Nat Nat (\\m. succ m) (plus k 0) k r) n`;

const IND_X = `let ind (P : Nat -> Type) (z : P 0) (s : (k : Nat) -> P k -> P (succ k)) (n : Nat) : P n =
  natrec n of 0 => z | succ k, r => s k r`;
// chapter 22: the lemmas of chapter 21, with implicit arguments, and J's motive found by unification
const IMP_SYM = `let sym {A : Type} {x y : A} (e : Eq A x y) : Eq A y x =
  elimEq _ _ _ (refl _ _) _ e`;
const IMP_TRANS = `let trans {A : Type} {x y z : A} (p : Eq A x y) (q : Eq A y z) : Eq A x z =
  elimEq _ _ _ p _ q`;
const IMP_CONG = `let cong {A B : Type} {x y : A} (f : A -> B) (e : Eq A x y) : Eq B (f x) (f y) =
  elimEq _ _ _ (refl _ _) _ e`;
const IMP_TRANSPORT = `let transport {A : Type} {x y : A} (P : A -> Type) (e : Eq A x y) (p : P x) : P y =
  elimEq _ _ _ p _ e`;

export const DEP_EXAMPLES: DepExample[] = [
  // ---------- chapter 16: λΠ ----------
  dex('pi-answer', 'A type computed from a value', `
-- A function from booleans to types: a type family.
let Answer (b : Bool) : Type = if b then Nat else Bool

-- Answer true computes to Nat, and Answer false to Bool.
let x : Answer true = 42
let y : Answer false = true

-- The result: a type, computed.
Answer (if y then false else true)
`),
  dex('pi-answer-bad', 'The wrong answer', `
let Answer (b : Bool) : Type = if b then Nat else Bool

-- Answer false computes to Bool, and 42 is not a Bool.
let z : Answer false = 42
`),
  dex('pi-dependent', 'A dependent function', `
let Answer (b : Bool) : Type = if b then Nat else Bool

-- The type of the result depends on the value of the argument:
-- answer true is a number, answer false is a boolean.
let answer (b : Bool) : Answer b =
  if b then 42 else false

answer true
`),
  dex('pi-vec', 'Vectors that know their length', `
${VEC}

let nil : Vec 0 = unit
let cons (n : Nat) (x : Nat) (v : Vec n) : Vec (succ n) = (x, v)
let head (n : Nat) (v : Vec (succ n)) : Nat = fst v
let tail (n : Nat) (v : Vec (succ n)) : Vec n = snd v

let v : Vec 3 = (1, 2, 3, unit)
head 1 (tail 2 v)
`),
  dex('pi-head-bad', 'The head of an empty vector', `
${VEC}

let nil : Vec 0 = unit
let head (n : Nat) (v : Vec (succ n)) : Nat = fst v

-- head needs a vector of length succ n, for some n.
-- nil has length 0, which is not succ of anything.
head 0 nil
`),
  dex('pi-replicate', 'Recursion with a moving type', `
${VEC}
${PLUS}

-- The result type, Vec n, mentions n: each step of the
-- recursion builds a vector one longer than the last.
let replicate (n : Nat) (x : Nat) : Vec n =
  natrec n of 0 => unit | succ k, r => (x, r)

-- The vector to recurse on comes last, in the result type,
-- so that the type of each step can mention its length.
let append (m n : Nat) (ys : Vec n) : Vec m -> Vec (plus m n) =
  natrec m of
    0 => \\xs. ys
  | succ k, r => \\xs. (fst xs, r (snd xs))

append 2 3 (replicate 3 0) (8, 9, unit)
`),
  dex('pi-printf', 'A function with n arguments', `
${PLUS}

-- Args n: the type of a function that takes n more numbers.
let Args (n : Nat) : Type =
  natrec n of 0 => Nat | succ k, A => Nat -> A

-- sum n takes n numbers and adds them up.
let sumFrom (n : Nat) : Nat -> Args n =
  natrec n of 0 => \\acc. acc | succ k, r => \\acc x. r (plus acc x)
let sum (n : Nat) : Args n = sumFrom n 0

sum 3 1 2 3
`),
  dex('pi-sigma', 'Dependent pairs', `
${VEC}
${PLUS}

-- A list: a length, and a vector of that length.
let List : Type = (n : Nat) * Vec n

let total (n : Nat) : Vec n -> Nat =
  natrec n of 0 => \\v. 0 | succ k, r => \\v. plus (fst v) (r (snd v))
let sumList (l : List) : Nat = total (fst l) (snd l)

let l : List = (3, 1, 2, 3, unit)
sumList l
`),
  dex('pi-sigma-bad', 'A list that lies about its length', `
${VEC}

let List : Type = (n : Nat) * Vec n

-- The first component says 2, so the second must be a Vec 2.
let l : List = (2, 1, 2, 3, unit)
`),
  dex('pi-logic', 'Predicate logic', `
-- Two assumptions: a type of people, and a relation between them.
postulate Person : Type
postulate Loves : Person -> Person -> Type

-- If someone loves everyone, then everyone is loved by someone.
let lemma : (exists x : Person. forall y : Person. Loves x y)
         -> forall y : Person. exists x : Person. Loves x y
  = \\p y. (fst p, snd p y)

-- If nobody is P, then everyone is not P.
postulate P : Person -> Type
let noneNot : ((exists x : Person. P x) -> Empty) -> forall x : Person. P x -> Empty
  = \\h x px. h (x, px)
`),
  dex('pi-equality', 'Proofs about numbers', `
${PLUS}

-- Eq m n is Unit when m and n are the same number, and Empty
-- otherwise: a proposition with a proof exactly when it is true.
let IsZero (n : Nat) : Type = natrec n of 0 => Unit | succ k, r => Empty
let Eq (m : Nat) : Nat -> Type =
  natrec m of
    0 => \\n. IsZero n
  | succ k, E => \\n. natrec n of 0 => Empty | succ j, r => E j

-- Proofs by computation: the checker computes Eq (plus 2 2) 4 to Unit.
let twoTwo : Eq (plus 2 2) 4 = unit
let three : exists n : Nat. Eq (plus n n) 6 = (3, unit)

-- For every n, by induction on n.
let refl (n : Nat) : Eq n n =
  natrec n of 0 => unit | succ k, r => r

-- plus recurses on its first argument, so 0 + n computes to n ...
let zeroPlus (n : Nat) : Eq (plus 0 n) n = refl n

-- ... but n + 0 doesn't compute when n is a variable: induction.
let plusZero (n : Nat) : Eq (plus n 0) n =
  natrec n of 0 => unit | succ k, r => r
`),
  dex('pi-equality-bad', 'A false proposition', `
${PLUS}

let IsZero (n : Nat) : Type = natrec n of 0 => Unit | succ k, r => Empty
let Eq (m : Nat) : Nat -> Type =
  natrec m of
    0 => \\n. IsZero n
  | succ k, E => \\n. natrec n of 0 => Empty | succ j, r => E j

let refl (n : Nat) : Eq n n =
  natrec n of 0 => unit | succ k, r => r

-- 2 + 2 = 5 computes to Empty, which has no proof.
let wrong : Eq (plus 2 2) 5 = unit

-- n + 0 = n is true, but Eq (plus n 0) n is not Eq n n:
-- the checker can't compute plus n 0 without knowing n.
let tooFast (n : Nat) : Eq (plus n 0) n = refl n
`),
  dex('pi-poly-bad', 'Not a type of values', `
-- A Π over Type would be polymorphism: the identity for every type.
-- λΠ doesn't allow it; chapter 17 will.
let id (A : Type) (x : A) : A = x
`),

  // ---------- chapter 17: the λ-cube and the Calculus of Constructions ----------
  coc('coc-tour', 'One program, four kinds of functions', `
-- (Type, Type): from values to values
let twice (f : Nat -> Nat) (x : Nat) : Nat = f (f x)

-- (Kind, Type): from types to values, polymorphism
let id (A : Type) (x : A) : A = x

-- (Kind, Kind): from types to types, a type operator
let Pair (A : Type) : Type = A * A

-- (Type, Kind): from values to types, a type family
let Vec (n : Nat) : Type =
  natrec n of 0 => Unit | succ k, V => Nat * V

-- All of them at once: vectors of any type, and their map.
let VecOf (A : Type) (n : Nat) : Type =
  natrec n of 0 => Unit | succ k, V => A * V
let map (A B : Type) (f : A -> B) (n : Nat) : VecOf A n -> VecOf B n =
  natrec n of 0 => \\v. unit | succ k, r => \\v. (f (fst v), r (snd v))

map Nat Bool (\\x. natrec x of 0 => true | succ k, r => false) 3 (0, 5, 0, unit)
`),
  coc('coc-poly', 'A type that contains itself', `
let id (A : Type) (x : A) : A = x
let compose (A B C : Type) (g : B -> C) (f : A -> B) (x : A) : C = g (f x)

-- The type of id quantifies over every type, and is a Type.
let Id : Type = (A : Type) -> A -> A

-- So id can be applied to its own type, and to itself.
let idid : Id = id Id id

compose Nat Nat Nat (\\n. succ n) (idid Nat) 41
`),
  coc('coc-church', 'Numbers as functions', `
-- Booleans: a choice between two values of any type X.
let CBool : Type = (X : Type) -> X -> X -> X
let ctrue : CBool = \\X t f. t
let cfalse : CBool = \\X t f. f
let cnot (b : CBool) : CBool = \\X t f. b X f t

-- Numbers: n applies s to z, n times, for any type X.
let CNat : Type = (X : Type) -> X -> (X -> X) -> X
let czero : CNat = \\X z s. z
let csucc (n : CNat) : CNat = \\X z s. s (n X z s)
let cplus (m n : CNat) : CNat = \\X z s. m X (n X z s) s
-- m times: add n, starting from zero. Here X is CNat itself.
let cmult (m n : CNat) : CNat = m CNat czero (cplus n)

-- Back to built-in numbers: zero becomes 0, and s becomes succ.
let toNat (n : CNat) : Nat = n Nat 0 (\\k. succ k)

let two : CNat = csucc (csucc czero)
let three : CNat = csucc two
toNat (cmult two three)
`),
  coc('coc-data', 'Pairs, sums and lists', `
-- Each type operator says how the data is used: a pair is used by
-- a function of both components, a sum by a function for each case.
let Prod (A B : Type) : Type = (X : Type) -> (A -> B -> X) -> X
let pair (A B : Type) (a : A) (b : B) : Prod A B = \\X k. k a b
let first (A B : Type) (p : Prod A B) : A = p A (\\a b. a)
let second (A B : Type) (p : Prod A B) : B = p B (\\a b. b)

let Sum (A B : Type) : Type = (X : Type) -> (A -> X) -> (B -> X) -> X
let inl (A B : Type) (a : A) : Sum A B = \\X l r. l a
let inr (A B : Type) (b : B) : Sum A B = \\X l r. r b

-- A list is its own fold.
let List (A : Type) : Type = (X : Type) -> X -> (A -> X -> X) -> X
let nil (A : Type) : List A = \\X n c. n
let cons (A : Type) (x : A) (xs : List A) : List A = \\X n c. c x (xs X n c)

let plus (m n : Nat) : Nat = natrec m of 0 => n | succ k, r => succ r
let sum (xs : List Nat) : Nat = xs Nat 0 plus
let size (e : Sum Nat Bool) : Nat = e Nat (\\n. n) (\\b. if b then 1 else 0)

sum (cons Nat (first Nat Bool (pair Nat Bool 3 true))
      (cons Nat (size (inr Nat Bool true)) (nil Nat)))
`),
  coc('coc-logic', 'Higher-order logic', `
-- A proposition is a type, and a proof is a program.
-- False: a proof of it would prove every proposition.
let False : Type = (P : Type) -> P
let Not (A : Type) : Type = A -> False
let And (A B : Type) : Type = (C : Type) -> (A -> B -> C) -> C
let Or (A B : Type) : Type = (C : Type) -> (A -> C) -> (B -> C) -> C

let explode (A : Type) (f : False) : A = f A
let andComm (A B : Type) (p : And A B) : And B A = \\C k. p C (\\a b. k b a)
let orComm (A B : Type) (p : Or A B) : Or B A = \\C l r. p C r l

-- Some x : A has the property P: whatever C you want, if you can
-- get it from any witness and its proof, you get it.
let Ex (A : Type) (P : A -> Type) : Type = (C : Type) -> ((x : A) -> P x -> C) -> C
let exIntro (A : Type) (P : A -> Type) (x : A) (px : P x) : Ex A P = \\C k. k x px

-- If nothing has the property P, then each x doesn't have it.
let notEx (A : Type) (P : A -> Type) (h : Not (Ex A P)) (x : A) : Not (P x) =
  \\px. h (exIntro A P x px)

-- A quantifier over properties: every property of x, x has.
let selfish (A : Type) (x : A) : (P : A -> Type) -> P x -> P x = \\P px. px
`),
  coc('coc-leibniz', 'Equality, as Leibniz defined it', `
-- x and y are equal when every property of x is a property of y.
let Eq (A : Type) (x y : A) : Type = (P : A -> Type) -> P x -> P y

let refl (A : Type) (x : A) : Eq A x x = \\P px. px
let sym (A : Type) (x y : A) (e : Eq A x y) : Eq A y x =
  e (\\z. Eq A z x) (refl A x)
let trans (A : Type) (x y z : A) (e1 : Eq A x y) (e2 : Eq A y z) : Eq A x z =
  e2 (\\w. Eq A x w) e1

-- A proof by computation: plus 2 2 computes to 4.
let plus (m n : Nat) : Nat = natrec m of 0 => n | succ k, r => succ r
let twoTwo : Eq Nat (plus 2 2) 4 = refl Nat 4

-- true is not false: here is a property that true has and false doesn't.
let False : Type = (P : Type) -> P
let trueNotFalse (e : Eq Bool true false) : False =
  e (\\b. if b then Unit else False) unit
`),
  coc('coc-ind', 'Induction is a function', `
let Eq (A : Type) (x y : A) : Type = (P : A -> Type) -> P x -> P y
let refl (A : Type) (x : A) : Eq A x x = \\P px. px
let plus (m n : Nat) : Nat = natrec m of 0 => n | succ k, r => succ r

-- The principle of induction, as a type: for every property P of numbers...
let Induction : Type =
  (P : Nat -> Type) -> P 0 -> ((k : Nat) -> P k -> P (succ k)) -> (n : Nat) -> P n
-- ... and its proof, by dependent recursion.
let ind : Induction = \\P z s n. natrec n of 0 => z | succ k, r => s k r

-- Equal numbers have equal successors.
let congSucc (m n : Nat) (e : Eq Nat m n) : Eq Nat (succ m) (succ n) =
  e (\\z. Eq Nat (succ m) (succ z)) (refl Nat (succ m))

-- n + 0 = n, by calling ind with the property to prove.
let plusZero : (n : Nat) -> Eq Nat (plus n 0) n =
  ind (\\n. Eq Nat (plus n 0) n) (refl Nat 0) (\\k e. congSucc (plus k 0) k e)
`),
  coc('coc-limits-bad', 'What Church numerals can’t do', `
let CNat : Type = (X : Type) -> X -> (X -> X) -> X
let czero : CNat = \\X z s. z
let csucc (n : CNat) : CNat = \\X z s. s (n X z s)

-- Induction on Church numerals? n can only build a value of one
-- type X, chosen in advance. Here the type would have to change at
-- each step: P czero, then P (csucc czero), and so on.
let ind (P : CNat -> Type) (z : P czero) (s : (k : CNat) -> P k -> P (csucc k)) (n : CNat) : P n =
  n (P n) z (\\p. p)

-- A property of Church booleans, true of ctrue and false of cfalse?
-- It needs X := Type, but Type is not a Type: its type is Kind.
let CBool : Type = (X : Type) -> X -> X -> X
let IsTrue (b : CBool) : Type = b Type Unit Empty
`),
  dex('coc-star', 'Type : Type', `
-- In λ*, Type is a Type, and Kind is gone.
let T : Type = Type
let id (A : Type) (x : A) : A = x
let N : Type = id Type Nat

-- Church booleans can now compute types...
let CBool : Type = (X : Type) -> X -> X -> X
let ctrue : CBool = \\X t f. t
let IsTrue (b : CBool) : Type = b Type Unit Empty
let yes : IsTrue ctrue = unit

-- ... and a pair can hold a type, with fst to get it back.
let Packed : Type = (A : Type) * A
let p : Packed = (Nat, 3)
fst p
`, 'λ*'),

  // ---------- chapter 18: the logical framework ----------
  lf('lf-even', 'A judgment and its rules', `
${NAT_SIG}

-- A judgment, "n is even", and its two rules.
postulate Even : nat -> Type
postulate evenZ : Even z
postulate evenSS : (n : nat) -> Even n -> Even (s (s n))

-- A derivation of "4 is even" is a term, and checking it is type checking.
let four : nat = s (s (s (s z)))
let fourEven : Even four = evenSS (s (s z)) (evenSS z evenZ)

Even four
`),
  lf('lf-plus', 'Functions as relations', `
${NAT_SIG}

-- LF can't compute: addition is a judgment Plus m n p, "m + n = p".
postulate Plus : nat -> nat -> nat -> Type
postulate plusZ : (n : nat) -> Plus z n n
postulate plusS : (m n p : nat) -> Plus m n p -> Plus (s m) n (s p)

let two : nat = s (s z)
let twoTwo : Plus two two (s (s two)) = plusS (s z) two (s two) (plusS z two two (plusZ two))

-- Change the last number: 2 + 2 = 3 has no derivation.
Plus two two (s (s two))
`),
  lf('lf-builtin-bad', 'Nothing built in', `
-- LF has no numbers of its own, no natrec, no if, no pairs.
let two : Nat = 2
let Small (n : Nat) : Type = natrec n of 0 => Unit | succ k, r => Empty
`),
  lf('lf-hoas', 'Syntax with binders', `
${STLC_SYNTAX}

-- λx:nat. succ x, and λf:nat→nat. λx:nat. f (f x)
let succFn : tm = lam nat (\\x. s x)
let twice : tm = lam (arr nat nat) (\\f. lam nat (\\x. app f (app f x)))

-- Substitution is LF's own: the body of a λ is a function, so
-- substituting z for x is applying it to z.
let body : tm -> tm = \\x. s x
let substituted : tm = body z

tm
`),
  lf('lf-typing', 'Typing derivations as terms', `
${STLC_SYNTAX}

${STLC_TYPING}

let succFn : tm = lam nat (\\x. s x)

-- The derivation of (λx:nat. succ x) 0 : nat. The premise of ofLam is a
-- function: given any x, and a proof d that x : nat, it proves succ x : nat.
let deriv : Of (app succFn z) nat =
  ofApp nat nat succFn z (ofLam nat nat (\\x. s x) (\\x d. ofS x d)) ofZ

Of (app succFn z) nat
`),
  lf('lf-typing-bad', 'A derivation that doesn’t prove its conclusion', `
${STLC_SYNTAX}

${STLC_TYPING}

let succFn : tm = lam nat (\\x. s x)

-- The body's derivation forgets the succ: d proves x : nat, not succ x : nat.
let deriv : Of (app succFn z) nat =
  ofApp nat nat succFn z (ofLam nat nat (\\x. s x) (\\x d. d)) ofZ
`),
  dex('lf-exotic', 'An exotic term', `
-- Formulas, with a quantifier over booleans. The variable of "all" is a
-- built-in Bool, which λP has and LF doesn't.
postulate prop : Type
postulate tt : prop
postulate ff : prop
postulate and : prop -> prop -> prop
postulate atom : Bool -> prop
postulate all : (Bool -> prop) -> prop

-- "for every b, b and b": the body is a formula, with b in it.
let good : prop = all (\\b. and (atom b) (atom b))

-- The body looks at b, with if. No formula is written this way.
let exotic : prop = all (\\b. if b then tt else ff)
`, 'λP'),
  lf('lf-pres', 'Preservation, case by case', `
${STLC_SYNTAX}

${STLC_TYPING}

${STLC_STEP}

${PRES_HEAD}

-- β: the substitution lemma is an application, de v dv.
postulate presBeta : (t1 t2 : tp) -> (e : tm -> tm) -> (v : tm)
  -> (de : (x : tm) -> Of x t1 -> Of (e x) t2) -> (dv : Of v t1)
  -> Pres (app (lam t1 e) v) (e v) t2 (stepBeta t1 e v)
       (ofApp t1 t2 (lam t1 e) v (ofLam t1 t2 e de) dv) (de v dv)

${PRES_CASES}
`),
  lf('lf-pres-bad', 'A wrong case', `
${STLC_SYNTAX}

${STLC_TYPING}

${STLC_STEP}

${PRES_HEAD}

-- The derivation after the step is wrong: dv proves v : t1, not e v : t2.
postulate presBeta : (t1 t2 : tp) -> (e : tm -> tm) -> (v : tm)
  -> (de : (x : tm) -> Of x t1 -> Of (e x) t2) -> (dv : Of v t1)
  -> Pres (app (lam t1 e) v) (e v) t2 (stepBeta t1 e v)
       (ofApp t1 t2 (lam t1 e) v (ofLam t1 t2 e de) dv) dv
`),
  // ---------- chapter 19: deciding equality, normalization by evaluation ----------
  dex('nbe-open', 'Computing with unknowns', `
${PLUS}

-- A predicate on numbers, with nothing known about it.
postulate P : Nat -> Type

-- plus recurses on its first argument. Here it is 0 or 2, so plus
-- computes, even though n is unknown.
let zeroPlus (n : Nat) (x : P (plus 0 n)) : P n = x
let twoPlus (n : Nat) (x : P (plus 2 n)) : P (succ (succ n)) = x

-- With n first, plus is stuck: it waits for n.
let plusTwo (n : Nat) : Nat = plus n 2
plusTwo
`),
  dex('nbe-open-bad', 'Stuck on a variable', `
${PLUS}

${VEC}

postulate P : Nat -> Type

-- plus n 0 is stuck on n, so it is not definitionally equal to n.
let plusZero (n : Nat) (x : P (plus n 0)) : P n = x

-- Vec (plus n 2) is stuck too: it is not visibly a pair type.
let pairs (n : Nat) (v : Vec (plus n 2)) : Nat * Nat * Vec n = v
`),
  dex('nbe-conv', 'Comparing step by step', `
${PLUS}

${VEC}

postulate P : Nat -> Type

-- Both sides are P applied to something, and P is unknown:
-- compare the arguments.
let swap (m n : Nat) (x : P (plus (succ m) n)) : P (succ (plus m n)) = x

-- Vec (plus 2 n) computes to a pair type, one constructor at a time.
let pairs (n : Nat) (v : Vec (plus 2 n)) : Nat * Nat * Vec n = v
`),
  dex('nbe-eta', 'η: functions and pairs', `
postulate P : (Nat -> Nat) -> Type

-- f and \\n. f n are different normal forms. They are equal by η:
-- applied to any n, both give f n.
let eta (f : Nat -> Nat) (x : P f) : P (\\n. f n) = x

postulate Q : Nat * Nat -> Type

-- A pair is equal to p when its parts are fst p and snd p.
let etaPair (p : Nat * Nat) (x : Q p) : Q (fst p, snd p) = x
`),
  dex('nbe-eval', 'Evaluating with unknowns', `
${PLUS}

${VEC}

-- Vectors of length 2 + n, for an unknown n.
let W (n : Nat) : Type = Vec (plus 2 n)

-- The last line is evaluated by the NbE tab.
W
`),
  // ---------- chapter 20: inductive types ----------
  coc('ind-nat', 'Numbers, declared', `
-- The natural numbers, from scratch: a type, and two ways to build one.
${N_DECL}

-- elimN is declared too. Its cases say what to do with zero, and with
-- suc k, given r, the result for k: this is natrec.
${PLUS_N}

let double (n : N) : N =
  elimN (\\n. N) zero (\\k r. suc (suc r)) n

let two : N = suc (suc zero)

plus two (double two)
`),
  coc('ind-induction', 'Induction is recursion', `
${N_DECL}

${PLUS_N}

${EQ_N}

-- Proofs by induction: the same eliminator, with a motive that
-- depends on the number.
let reflN (n : N) : EqN n n =
  elimN (\\n. EqN n n) unit (\\k r. r) n

let plusZero (n : N) : EqN (plus n zero) n =
  elimN (\\n. EqN (plus n zero) n) unit (\\k r. r) n

let plusSucc (m n : N) : EqN (plus m (suc n)) (suc (plus m n)) =
  elimN (\\m. EqN (plus m (suc n)) (suc (plus m n))) (reflN n) (\\k r. r) m
`),
  coc('ind-induction-bad', 'Not by computation', `
${N_DECL}

${PLUS_N}

${EQ_N}

let reflN (n : N) : EqN n n =
  elimN (\\n. EqN n n) unit (\\k r. r) n

-- plus n zero is stuck on n: this needs induction.
let tooFast (n : N) : EqN (plus n zero) n = reflN n
`),
  coc('ind-list', 'Lists: a parameter', `
${LIST_DECL}

let length (A : Type) (l : List A) : Nat =
  elimList A (\\l. Nat) 0 (\\x xs r. succ r) l

let append (A : Type) (l m : List A) : List A =
  elimList A (\\l. List A) m (\\x xs r. cons A x r) l

let map (A B : Type) (f : A -> B) (l : List A) : List B =
  elimList A (\\l. List B) (nil B) (\\x xs r. cons B (f x) r) l

let l12 : List Nat = cons Nat 1 (cons Nat 2 (nil Nat))

map Nat Nat (\\n. succ n) (append Nat l12 l12)
`),
  coc('ind-vec', 'Vectors: an index', `
${VEC_DECL}

${PLUS}

-- The motive takes the index too: the length of the vector it looks at.
let append (A : Type) (m n : Nat) (xs : Vec A m) (ys : Vec A n) : Vec A (plus m n) =
  elimVec A (\\m xs. Vec A (plus m n)) ys
    (\\k x xs r. vcons A (plus k n) x r) m xs

let v1 : Vec Bool 1 = vcons Bool 0 true (vnil Bool)

append Bool 1 1 v1 v1
`),
  coc('ind-even', 'Even: a family of proofs', `
-- Even n is a proposition about n, and its two constructors are the
-- two rules that prove it.
data Even : Nat -> Type where
  | ezero : Even 0
  | estep : (n : Nat) -> (e : Even n) -> Even (succ (succ n))

let four : Even 4 = estep 2 (estep 0 ezero)

-- No proof of Even 1: by induction on the proof, with a motive that is
-- Unit at every even index, and Empty at 1.
let NotOne (n : Nat) : Type =
  natrec n of 0 => Unit | succ k, r => (natrec k of 0 => Empty | succ j, s => Unit)

let notOne (e : Even 1) : Empty =
  elimEven (\\n e. NotOne n) unit (\\n e r. unit) 1 e
`),
  coc('ind-zoo', 'Old types, declared', `
-- The built-in types of chapter 16 are inductive types too.
data B : Type where
  | yes : B
  | no : B

-- elimB is if: one case per constructor, and nothing recursive.
let not (b : B) : B = elimB (\\b. B) no yes b

-- No constructor, so no case: elimVoid is absurd.
data Void : Type where

let absurdV (A : Type) (v : Void) : A = elimVoid (\\v. A) v

data Or (A C : Type) : Type where
  | inl : (a : A) -> Or A C
  | inr : (c : C) -> Or A C

-- A dependent pair: the type of the second component depends on the first.
data Sig (A : Type) (F : A -> Type) : Type where
  | pair : (a : A) -> (b : F a) -> Sig A F

let first (A : Type) (F : A -> Type) (p : Sig A F) : A =
  elimSig A F (\\p. A) (\\a b. a) p

let second (A : Type) (F : A -> Type) (p : Sig A F) : F (first A F p) =
  elimSig A F (\\p. F (first A F p)) (\\a b. b) p
`),
  coc('ind-positivity-bad', 'Not positive', `
-- Chapter 18's tm, as an inductive type: rejected.
data Tm : Type where
  | lam : (f : Tm -> Tm) -> Tm
  | app : (t u : Tm) -> Tm

-- Positive, but not strictly: rejected too.
data T : Type where
  | mkT : (f : (T -> Bool) -> Bool) -> T

-- T2 only on the right of arrows: strictly positive, accepted.
data T2 : Type where
  | leaf : T2
  | branch : (f : Nat -> T2) -> T2
`),
  coc('ind-paradox', 'Unsafe: a proof of Empty', `
-- Bad -> Empty, to the left of an arrow. unsafe skips the positivity check.
unsafe data Bad : Type where
  | mk : (f : Bad -> Empty) -> Bad

-- Take a Bad apart, to get its function back.
let unmk (b : Bad) : Bad -> Empty =
  elimBad (\\b. Bad -> Empty) (\\f. f) b

let self (b : Bad) : Empty = unmk b b

-- A proof of Empty, and a program that never stops.
let boom : Empty = self (mk self)

boom
`),
  coc('ind-box-bad', 'A box for types', `
-- A constructor that stores a type: rejected.
data Box : Type where
  | box : (A : Type) -> Box
`),
  // ---------- chapter 21: equality ----------
  coc('eq-refl', 'Equality, declared', `
${EQ_DECL}

${PLUS}

-- refl proves x = x. The checker accepts it for plus 2 2 = 4,
-- because plus 2 2 computes to 4.
let twoTwo : Eq Nat (plus 2 2) 4 = refl Nat 4

-- plus 0 n computes to n, even for an unknown n.
let zeroPlus (n : Nat) : Eq Nat (plus 0 n) n = refl Nat n

-- Any type will do, functions included.
let idId : Eq (Nat -> Nat) (\\n. n) (\\m. m) = refl (Nat -> Nat) (\\n. n)
`),
  coc('eq-refl-bad', 'Not by refl', `
${EQ_DECL}

${PLUS}

-- plus n 0 is stuck on n: refl can't prove this.
let plusZero (n : Nat) : Eq Nat (plus n 0) n = refl Nat n

-- 2 + 2 is not 5: no proof by refl, and no other constructor.
let twoTwoFive : Eq Nat (plus 2 2) 5 = refl Nat 4
`),
  coc('eq-cong-steps', 'cong, step by step', `
${EQ_DECL}

-- Fixed names, so that each step can be its own line.
postulate A : Type
postulate B : Type
postulate f : A -> B
postulate x : A

-- Step 1. The goal is Eq B (f x) (f y). Make y (and the proof e) the
-- inputs: that's the motive.
let P (y : A) (e : Eq A x y) : Type = Eq B (f x) (f y)

-- Step 2. The base case: the motive at y := x, e := refl A x.
-- P x (refl A x) computes to Eq B (f x) (f x), and refl proves that.
let base : P x (refl A x) = refl B (f x)

-- Step 3. J turns the base case into a proof for any y and e.
let cong (y : A) (e : Eq A x y) : P y e = elimEq A x P base y e

-- When e really is refl, J computes: the result is the base case.
cong x (refl A x)
`),
  coc('eq-cong-bad', 'A wrong base case', `
${EQ_DECL}

postulate A : Type
postulate B : Type
postulate f : A -> B
postulate x : A

let P (y : A) (e : Eq A x y) : Type = Eq B (f x) (f y)

-- The base case is checked at y := x, so it can't mention y.
let cong (y : A) (e : Eq A x y) : P y e = elimEq A x P (refl B (f y)) y e
`),
  coc('eq-j', 'J: what equality can do', `
${EQ_DECL}

-- J is elimEq. Each proof below chooses its motive.
${J_SYM}

${J_TRANS}

${J_CONG}

${J_TRANSPORT}

${PLUS}

-- On refl, J computes: this is refl Nat 4.
sym Nat (plus 2 2) 4 (refl Nat 4)
`),
  coc('eq-use', 'Rewriting with a proof', `
${EQ_DECL}

${J_CONG}

${J_TRANSPORT}

${PLUS}

-- Induction, as a function (chapter 17).
${IND}

-- n + 0 = n, by induction: the proof that refl couldn't give.
${PLUS_ZERO}

-- Chapter 19's example, rejected there. Now: rewrite with plusZero.
postulate P : Nat -> Type
let use (n : Nat) (x : P (plus n 0)) : P n =
  transport Nat P (plus n 0) n (plusZero n) x

${VEC_DECL}

let append (A : Type) (m n : Nat) (xs : Vec A m) (ys : Vec A n) : Vec A (plus m n) =
  elimVec A (\\m xs. Vec A (plus m n)) ys
    (\\k x xs r. vcons A (plus k n) x r) m xs

-- append xs vnil has length plus n 0, not n: rewrite its type.
let appendNil (A : Type) (n : Nat) (xs : Vec A n) : Vec A n =
  transport Nat (\\m. Vec A m) (plus n 0) n (plusZero n) (append A n 0 xs (vnil A))

appendNil Nat 2 (vcons Nat 1 7 (vcons Nat 0 8 (vnil Nat)))
`),
  coc('eq-constructors', 'Different constructors, different values', `
${EQ_DECL}

${J_CONG}

${J_TRANSPORT}

data B : Type where
  | yes : B
  | no : B

-- A property that yes has and no doesn't: Unit at yes, Empty at no.
let IsYes (b : B) : Type = elimB (\\b. Type) Unit Empty b

let yesNotNo (e : Eq B yes no) : Empty = transport B IsYes yes no e unit

-- The same idea for numbers: 0 is not a successor.
let IsZero (n : Nat) : Type = natrec n of 0 => Unit | succ k, r => Empty

let zeroNotSucc (n : Nat) (e : Eq Nat 0 (succ n)) : Empty =
  transport Nat IsZero 0 (succ n) e unit

-- succ is injective: apply pred to both sides.
let pred (n : Nat) : Nat = natrec n of 0 => 0 | succ k, r => k

let succInj (m n : Nat) (e : Eq Nat (succ m) (succ n)) : Eq Nat m n =
  cong Nat Nat pred (succ m) (succ n) e
`),
  coc('eq-leibniz', 'Leibniz equality, again', `
${EQ_DECL}

${J_TRANSPORT}

-- Chapter 17's equality: every property of x is a property of y.
let Leibniz (A : Type) (x y : A) : Type = (P : A -> Type) -> P x -> P y

-- From Eq to Leibniz: transport, for every P.
let toLeibniz (A : Type) (x y : A) (e : Eq A x y) : Leibniz A x y =
  \\P. transport A P x y e

-- From Leibniz to Eq: choose the property "x equals _".
let fromLeibniz (A : Type) (x y : A) (l : Leibniz A x y) : Eq A x y =
  l (\\z. Eq A x z) (refl A x)
`),
  coc('eq-proofs', 'Proofs about proofs', `
${EQ_DECL}

${J_SYM}

${J_TRANS}

-- The motive mentions the proof e itself. By J, it is enough to
-- prove it when e is refl, where both sides compute to refl.
let symSym (A : Type) (x y : A) (e : Eq A x y) : Eq (Eq A x y) (sym A y x (sym A x y e)) e =
  elimEq A x (\\y e. Eq (Eq A x y) (sym A y x (sym A x y e)) e)
    (refl (Eq A x x) (refl A x)) y e

-- refl is a unit for trans, on the left.
let transReflLeft (A : Type) (x y : A) (e : Eq A x y) : Eq (Eq A x y) (trans A x x y (refl A x) e) e =
  elimEq A x (\\y e. Eq (Eq A x y) (trans A x x y (refl A x) e) e)
    (refl (Eq A x x) (refl A x)) y e
`),
  coc('eq-k-bad', 'Is every loop refl?', `
${EQ_DECL}

-- K: a property of all proofs of x = x holds if it holds of refl.
-- J needs a motive for every y, and here the proof's type is Eq A x x.
let K (A : Type) (x : A) (P : Eq A x x -> Type) (d : P (refl A x)) (e : Eq A x x) : P e =
  elimEq A x (\\y q. P q) d x e
`),
  coc('eq-funext', 'An axiom that doesn’t compute', `
${EQ_DECL}

${J_TRANSPORT}

-- Two functions that agree on every argument are equal? J can't prove
-- it. Postulate it:
postulate funext : (A B : Type) -> (f g : A -> B) ->
  ((x : A) -> Eq B (f x) (g x)) -> Eq (A -> B) f g

let idEq : Eq (Nat -> Nat) (\\n. n) (\\n. n) =
  funext Nat Nat (\\n. n) (\\n. n) (\\n. refl Nat n)

-- J only computes on refl, and funext is not refl: this is stuck.
transport (Nat -> Nat) (\\f. Nat) (\\n. n) (\\n. n) idEq 5
`),

  // ---------- chapter 22: a tiny proof assistant ----------
  coc('pa-goal-1', 'Step 1: the statement', `
${EQ_DECL}

${PLUS}

${J_CONG}

${IND_X}

-- Step 1: state the theorem, and leave the whole proof as a goal, ?.
-- The Goals tab says what it needs.
let plusZero (n : Nat) : Eq Nat (plus n 0) n = ?
`),
  coc('pa-goal-2', 'Step 2: induction', `
${EQ_DECL}

${PLUS}

${J_CONG}

${IND_X}

-- Step 2: by induction on n. ind takes the motive, then a proof for 0
-- and one for succ k: two new goals.
let plusZero (n : Nat) : Eq Nat (plus n 0) n =
  ind (\\x. Eq Nat (plus x 0) x) ?zero ?succ n
`),
  coc('pa-goal-3', 'Step 3: the two cases', `
${EQ_DECL}

${PLUS}

${J_CONG}

${IND_X}

-- Step 3: the zero case computes to Eq Nat 0 0, so refl proves it.
-- The succ case is a function of k and r: a λ, with a goal for its body.
let plusZero (n : Nat) : Eq Nat (plus n 0) n =
  ind (\\x. Eq Nat (plus x 0) x) (refl Nat 0) (\\k r. ?step) n
`),
  coc('pa-goal-4', 'Step 4: apply cong', `
${EQ_DECL}

${PLUS}

${J_CONG}

${IND_X}

-- Step 4: the goal is an equation with succ on both sides, so apply cong,
-- with a goal for each argument we haven't written yet. Only ?e stays
-- open: ?x and ?y are filled in by unification (see the Goals tab).
let plusZero (n : Nat) : Eq Nat (plus n 0) n =
  ind (\\x. Eq Nat (plus x 0) x) (refl Nat 0)
    (\\k r. cong Nat Nat (\\m. succ m) ?x ?y ?e) n
`),
  coc('pa-goal-5', 'Step 5: done', `
${EQ_DECL}

${PLUS}

${J_CONG}

${IND_X}

-- Step 5: ?e has the type of r, the induction hypothesis. ?x and ?y are
-- written out with what unification found. No goals left.
let plusZero (n : Nat) : Eq Nat (plus n 0) n =
  ind (\\x. Eq Nat (plus x 0) x) (refl Nat 0)
    (\\k r. cong Nat Nat (\\m. succ m) (plus k 0) k r) n

-- A finished proof computes.
plusZero 2
`),
  coc('pa-holes', 'Unknowns, found by unification', `
${EQ_DECL}

${PLUS}

-- Each _ is an unknown, ?1, ?2…, that the checker finds by unification.
let twoTwo : Eq Nat (plus 2 2) 4 = refl _ _
let zeroPlus (n : Nat) : Eq Nat (plus 0 n) n = refl _ _

-- A _ can be in a type, too.
let three : Eq _ 3 3 = refl Nat 3
`),
  coc('pa-holes-bad', 'Unknowns that can’t be found', `
${EQ_DECL}

${PLUS}

-- No solution: refl ?1 ?2 has the same thing on both sides, and plus 2 2
-- computes to 4, not 5.
let twoTwoFive : Eq Nat (plus 2 2) 5 = refl _ _

-- Every solution works: nothing says what ?1 and ?2 are.
let mystery = refl _ _
`),
  coc('pa-implicit', 'Implicit arguments', `
${EQ_DECL}

${PLUS}

${IND_X}

-- {A B : Type} {x y : A}: implicit parameters. Callers leave them out,
-- and the checker inserts an unknown for each.
let cong {A B : Type} {x y : A} (f : A -> B) (e : Eq A x y) : Eq B (f x) (f y) =
  elimEq A x (\\y e. Eq B (f x) (f y)) (refl B (f x)) y e

-- cong (\\m. succ m) r: two arguments instead of six.
let plusZero (n : Nat) : Eq Nat (plus n 0) n =
  ind (\\x. Eq Nat (plus x 0) x) (refl Nat 0) (\\k r. cong (\\m. succ m) r) n

-- An implicit argument can still be given, in braces.
let congSucc (m n : Nat) (e : Eq Nat m n) : Eq Nat (succ m) (succ n) =
  cong {Nat} {Nat} (\\x. succ x) e

plusZero 2
`),
  coc('pa-motive', 'Finding the motive', `
${EQ_DECL}

-- The parameters, the motive and the index of J, all left to
-- unification: ?P y e ≡ the goal gives ?P := λy e. the goal.
${IMP_SYM}

${IMP_TRANS}

${IMP_CONG}

${IMP_TRANSPORT}

-- sym, on refl, computes as before.
sym (refl Nat 4)
`),
  coc('pa-motive-use', 'Rewriting, with less to write', `
${EQ_DECL}

${PLUS}

${IND_X}

${IMP_CONG}

${IMP_TRANSPORT}

let plusZero (n : Nat) : Eq Nat (plus n 0) n =
  ind (\\x. Eq Nat (plus x 0) x) (refl _ _) (\\k r. cong (\\m. succ m) r) n

-- Chapter 21's two examples. transport keeps P explicit: it's the one
-- argument that says what to rewrite.
postulate P : Nat -> Type
let use (n : Nat) (x : P (plus n 0)) : P n = transport P (plusZero n) x

${VEC_DECL}

let append {A : Type} {m n : Nat} (xs : Vec A m) (ys : Vec A n) : Vec A (plus m n) =
  elimVec _ (\\m xs. Vec A (plus m n)) ys (\\k x xs r. vcons _ _ x r) _ xs

let appendNil {A : Type} {n : Nat} (xs : Vec A n) : Vec A n =
  transport (\\m. Vec A m) (plusZero n) (append xs (vnil A))

appendNil (vcons Nat 1 7 (vcons Nat 0 8 (vnil Nat)))
`),
  coc('pa-motive-bad', 'When the motive is not what you meant', `
${EQ_DECL}

${PLUS}

-- The goal mentions n twice, and unification abstracts both: the motive
-- it finds is λn e. Eq Nat n (plus n 0), and the base case doesn't fit.
let flip (n : Nat) (e : Eq Nat (plus n 0) n) : Eq Nat n (plus n 0) =
  elimEq _ _ _ (refl _ _) _ e

-- The index is 1, not a variable: ?P 1 e ≡ Eq Nat 1 1 has many solutions.
let one (e : Eq Nat 1 1) : Eq Nat 1 1 =
  elimEq _ _ _ (refl _ _) _ e
`),
  dex('pa-universes', 'A tower of universes', `
-- Type is a type, one universe up; and so on, forever.
let T0 : Type1 = Type
let T1 : Type2 = Type1

-- Cumulativity: a type of Type is also a type of Type1.
let N : Type1 = Nat

-- Equality for anything in Type1: values, and types too.
data Eq (A : Type1) (x : A) : (y : A) -> Type1 where
  | refl : Eq A x x

let natNat : Eq Type Nat Nat = refl Type Nat
let twoTwo : Eq Nat 2 2 = refl Nat 2

-- Transport along an equation between two types: from A to B.
let coe (A B : Type) (e : Eq Type A B) (a : A) : B =
  elimEq Type A (\\Y e. Y) a B e

coe Nat Nat natNat 3
`, 'CCω'),
  dex('pa-universes-bad', 'What universes forbid', `
-- Type is not a Type: there is no type of all types, so Girard's
-- paradox can't be written.
let U : Type = Type

-- A type in Type can't store a Type: Box would be a type of all types.
data Box : Type where
  | box : Type -> Box

-- One universe up, it can: Box1 is not in Type, so it is not among
-- the types it stores.
data Box1 : Type1 where
  | box1 : Type -> Box1
`, 'CCω'),
  coc('pa-lists', 'Theorems about lists', `
${EQ_DECL}

${PLUS}

${IMP_CONG}

${LIST_DECL}

let append {A : Type} (xs ys : List A) : List A =
  elimList _ (\\_. List A) ys (\\x xs r. cons _ x r) xs

let length {A : Type} (xs : List A) : Nat =
  elimList _ (\\_. Nat) 0 (\\x xs r. succ r) xs

-- By induction on xs: the motive comes from the goal, as for J.
let appendNil {A : Type} (xs : List A) : Eq (List A) (append xs (nil A)) xs =
  elimList _ _ (refl _ _) (\\x xs r. cong (cons A x) r) xs

let appendAssoc {A : Type} (xs ys zs : List A)
  : Eq (List A) (append (append xs ys) zs) (append xs (append ys zs)) =
  elimList _ _ (refl _ _) (\\x xs r. cong (cons A x) r) xs

let lengthAppend {A : Type} (xs ys : List A)
  : Eq Nat (length (append xs ys)) (plus (length xs) (length ys)) =
  elimList _ _ ?nil ?cons xs

length (append (cons Nat 1 (nil Nat)) (cons Nat 2 (nil Nat)))
`),
];

/** Chapter 23: programs of the linear λ-calculus, checked with the structural rules of `discipline` (linear unless said otherwise). */
export interface LinExample { id: string; title: string; source: string; discipline?: string }
const lex = (id: string, title: string, source: string, discipline?: string): LinExample => ({ id, title, source: source.trim() + '\n', ...(discipline ? { discipline } : {}) });

export const LIN_EXAMPLES: LinExample[] = [
  lex('lin-first', 'Each variable, exactly once', `
-- A -o B (shown A ⊸ B) is a function that uses its argument exactly once.
-- A * B (shown A ⊗ B) is a pair, taken apart with let (x, y) = … in …
let swap = \\p : A * B. let (a, b) = p in (b, a)
let compose = \\f : B -o C. \\g : A -o B. \\x : A. f (g x)
-- Both are fine in the STLC, but not here:
let dup = \\x : A. (x, x)
let kill = \\x : A. \\y : B. x
`),
  lex('lin-files', 'Files', `
-- An interface for files. Each operation takes the handle,
-- and the ones that leave the file open give a handle back.
axiom open : Unit -o File
axiom write : File -o File
axiom close : File -o Unit

-- Open, write twice, close.
let good = let f = open () in let f = write f in let f = write f in close f
-- Forgets to close the file.
let leak = let f = open () in let f = write f in ()
-- Writes after closing.
let useAfterClose = let f = open () in let () = close f in close (write f)
-- Closes twice.
let doubleClose = let f = open () in let () = close f in close f
`),
  lex('lin-with', 'Two kinds of and', `
axiom coffee : Coin -o Coffee
axiom tea : Coin -o Tea

-- A & B: both are on offer, and you get one of them.
-- Both sides use the same coin.
let menu = \\c : Coin. <coffee c, tea c>
let breakfast = \\c : Coin. fst (menu c)
-- A * B: you get both, so it takes two coins.
let both = \\c : Coin. \\d : Coin. (coffee c, tea d)
let cheat = \\c : Coin. (coffee c, tea c)
`),
  lex('lin-plus', 'One or the other', `
axiom write : File -o File
axiom close : File -o Unit

-- Both branches of an if must use the same variables.
let maybeWrite = \\b : Bool. \\f : File. if b then close (write f) else close f
let forget = \\b : Bool. \\f : File. if b then close f else ()
-- A + B (shown A ⊕ B): one of the two, and case handles both.
let finish = \\s : File + Unit. case s of inl f => close f | inr u => u
`),
  lex('lin-bang', 'As many as you like', `
-- !A: a value that can be copied and dropped.
-- let !x = … in … gives an unrestricted variable x.
let twice = \\f : !(A -o A). \\x : A. let !g = f in g (g x)
let copy = \\x : !A. let !y = x in (!y, !y)
let drop = \\x : !A. let !y = x in ()
-- Only a term that uses no linear variable can be made unrestricted.
let promote = \\x : A. !x
`),
  lex('lin-logic', 'Provable, or not', `
-- Each type is a proposition of linear logic, and each term its proof.
let comm = \\p : A * B. let (a, b) = p in (b, a)
let pick = \\p : A & B. fst p
let curry = \\f : A * B -o C. \\a : A. \\b : B. f (a, b)
let distrib = \\p : A * (B + C). let (a, s) = p in
  case s of inl b => inl (a, b) as A * B + A * C
          | inr c => inr (a, c) as A * B + A * C
-- Not provable: no proof of these is linear.
let contract = \\a : A. (a, a)
let weaken = \\p : A * B. let (a, b) = p in a
`),
];

/** Chapter 24: programs of the ownership language, a small Rust-like language with a borrow checker. */
export interface OwnExample { id: string; title: string; source: string; fn?: string }
const oex = (id: string, title: string, source: string, fn?: string): OwnExample => ({ id, title, source: source.trim() + '\n', ...(fn ? { fn } : {}) });

export const OWN_EXAMPLES: OwnExample[] = [
  oex('own-move', 'Moves', `
// Functions we only know by their signatures.
extern fn open() -> File;
extern fn close(f: File);
extern fn add(x: Int, y: Int) -> Int;

fn good() {
  let f = open();
  close(f);
}
fn twice() {
  let f = open();
  close(f);
  close(f);
}
fn alias() {
  let f = open();
  let g = f;
  close(f);
}
fn forget() {
  let f = open();
}
fn numbers() {
  let n = 1;
  let m = n;
  add(n, m);
}
`, 'twice'),
  oex('own-borrow', 'Borrowing', `
extern fn open() -> File;
extern fn read(f: &File) -> Int;
extern fn write(f: &mut File, n: Int);
extern fn close(f: File);

fn copyTwice() {
  let mut f = open();
  let n = read(&f);
  write(&mut f, n);
  write(&mut f, n);
  close(f);
}
fn readers() {
  let f = open();
  let r1 = &f;
  let r2 = &f;
  let n = read(r1);
  let m = read(r2);
  close(f);
}
fn notMut() {
  let f = open();
  write(&mut f, 1);
  close(f);
}
`, 'readers'),
  oex('own-conflict', 'One writer or many readers', `
extern fn newVec() -> Vec;
extern fn push(v: &mut Vec, n: Int);
// The result borrows from v: it points inside the vector.
extern fn get(v: &Vec, i: Int) -> &Int;

fn invalidate() {
  let mut v = newVec();
  push(&mut v, 1);
  let r = get(&v, 0);
  push(&mut v, 2);
  let x = *r;
}
fn fine() {
  let mut v = newVec();
  push(&mut v, 1);
  let r = get(&v, 0);
  let x = *r;
  push(&mut v, x);
}
fn twoWriters() {
  let mut v = newVec();
  let a = &mut v;
  let b = &mut v;
  push(a, 1);
  push(b, 2);
}
fn moveBorrowed() {
  let v = newVec();
  let r = &v;
  let w = v;
  let x = *get(r, 0);
}
`, 'invalidate'),
  oex('own-scope', 'Dangling references', `
extern fn newStr() -> Str;
extern fn len(s: &Str) -> Int;

fn dangling() {
  let r = {
    let s = newStr();
    &s
  };
  len(r);
}
fn fine() {
  let s = newStr();
  let r = {
    let t = &s;
    t
  };
  len(r);
}
`, 'dangling'),
  oex('own-lifetimes', 'Lifetimes in signatures', `
extern fn newStr() -> Str;
extern fn len(s: &Str) -> Int;
extern fn longer(x: &Str, y: &Str) -> Bool;

// The result borrows from x only.
fn first<'a>(x: &'a Str, y: &Str) -> &'a Str {
  x
}
// The result borrows from x or from y.
fn longest<'a>(x: &'a Str, y: &'a Str) -> &'a Str {
  if longer(x, y) { x } else { y }
}
fn useFirst() {
  let a = newStr();
  let r = {
    let b = newStr();
    first(&a, &b)
  };
  len(r);
}
fn useLongest() {
  let a = newStr();
  let r = {
    let b = newStr();
    longest(&a, &b)
  };
  len(r);
}
`, 'useLongest'),
  oex('own-bodies', 'Checking a signature', `
extern fn newStr() -> Str;

fn wrong<'a, 'b>(x: &'a Str, y: &'b Str) -> &'a Str {
  y
}
fn local<'a>(x: &'a Str) -> &'a Str {
  let s = newStr();
  &s
}
fn unnamed(x: &Str, y: &Str) -> &Str {
  x
}
fn one(x: &Str) -> &Str {
  x
}
`, 'local'),
];

/** Chapter 25: procedures of a small imperative language, with Hoare-logic annotations. */
export interface HoareExample { id: string; title: string; source: string; proc?: string; args?: string }
const hex = (id: string, title: string, source: string, proc?: string, args?: string): HoareExample =>
  ({ id, title, source: source.trim() + '\n', ...(proc ? { proc } : {}), ...(args ? { args } : {}) });

export const HOARE_EXAMPLES: HoareExample[] = [
  hex('hoare-swap', 'Swapping', `
// Swap two numbers. old(x) is the value x had when the procedure started.
proc swap(x, y)
  ensures x == old(y) && y == old(x)
{
  t := x;
  x := y;
  y := t;
}
// The same, without a temporary variable.
proc swapArith(x, y)
  ensures x == old(y) && y == old(x)
{
  x := x + y;
  y := x - y;
  x := x - y;
}
proc swapWrong(x, y)
  ensures x == old(y) && y == old(x)
{
  x := y;
  y := x;
}
`, 'swap', 'x = 3, y = 5'),
  hex('hoare-wp', 'Assignments', `
proc inc(x)
  requires x >= 0
  ensures x > 0
{
  x := x + 1;
}
proc twoSteps(x)
  requires x >= 0
  ensures z > x
{
  y := x * 2;
  z := y + 1;
}
proc tooWeak(x)
  requires x >= -1
  ensures x > 0
{
  x := x + 1;
}
`, 'twoSteps', 'x = 4'),
  hex('hoare-if', 'Conditionals', `
proc max(x, y)
  ensures m >= x && m >= y
  ensures m == x || m == y
{
  if x >= y {
    m := x;
  } else {
    m := y;
  }
}
proc abs(x)
  ensures r >= 0 && (r == x || r == -x)
{
  if x < 0 {
    r := -x;
  } else {
    r := x;
  }
}
// Forgot the else branch.
proc absWrong(x)
  ensures r >= 0 && (r == x || r == -x)
{
  if x < 0 {
    r := -x;
  }
}
`, 'max', 'x = 3, y = 7'),
  hex('hoare-loop', 'Loop invariants', `
// s = 1 + 2 + … + n, so that 2*s == n*(n+1).
proc sum(n)
  requires n >= 0
  ensures 2*s == n*(n+1)
{
  i := 0;
  s := 0;
  while i < n
    invariant 0 <= i && i <= n
    invariant 2*s == i*(i+1)
  {
    i := i + 1;
    s := s + i;
  }
}
// The invariant forgets that i <= n.
proc sumWeak(n)
  requires n >= 0
  ensures 2*s == n*(n+1)
{
  i := 0;
  s := 0;
  while i < n
    invariant 2*s == i*(i+1)
  {
    i := i + 1;
    s := s + i;
  }
}
// The two lines of the body are swapped.
proc sumWrong(n)
  requires n >= 0
  ensures 2*s == n*(n+1)
{
  i := 0;
  s := 0;
  while i < n
    invariant 0 <= i && i <= n
    invariant 2*s == i*(i+1)
  {
    s := s + i;
    i := i + 1;
  }
}
`, 'sum', 'n = 4'),
  hex('hoare-term', 'Termination', `
// Proved, and yet it loops forever when x != 42.
proc forever(x)
  ensures x == 42
{
  while x != 42
    invariant true
  {
    skip;
  }
}
// Integer division: x == q*y + r, with 0 <= r < y.
proc divide(x, y)
  requires x >= 0 && y > 0
  ensures x == q*y + r && 0 <= r && r < y
{
  q := 0;
  r := x;
  while r >= y
    invariant x == q*y + r && 0 <= r
    decreases r
  {
    r := r - y;
    q := q + 1;
  }
}
`, 'divide', 'x = 17, y = 5'),
];

/** Chapter 26: procedures over a heap, with separation-logic annotations. */
export interface SepExample { id: string; title: string; source: string; proc?: string }
const sex = (id: string, title: string, source: string, proc?: string): SepExample =>
  ({ id, title, source: source.trim() + '\n', ...(proc ? { proc } : {}) });

export const SEP_EXAMPLES: SepExample[] = [
  sex('sep-cells', 'Cells', `
// p and q point to two separate cells.
proc setP(p, q)
  requires p |-> 0 * q |-> 0
  ensures p |-> 1 * q |-> 0
{
  *p := 1;
}
// Here p and q are the same address: one cell, two names.
proc setAlias(p, q)
  requires p |-> 0 * q == p
  ensures p |-> 1 * q |-> 0
{
  *p := 1;
}
// a and b are logical variables: whatever the cells hold at the start.
proc swap(p, q)
  requires p |-> a * q |-> b
  ensures p |-> b * q |-> a
{
  x := *p;
  y := *q;
  *p := y;
  *q := x;
}
`, 'swap'),
  sex('sep-faults', 'Memory errors', `
proc useAfterFree(p)
  requires p |-> 5
  ensures emp
{
  free p;
  x := *p;
}
proc doubleFree(p)
  requires p |-> 5
  ensures emp
{
  free p;
  free p;
}
proc nullDeref()
  requires emp
  ensures emp
{
  p := null;
  *p := 1;
}
proc leak()
  requires emp
  ensures emp
{
  p := new(1);
}
proc ok()
  requires emp
  ensures emp
{
  p := new(1);
  *p := 2;
  free p;
}
`, 'useAfterFree'),
  sex('sep-frame', 'The frame rule', `
proc incr(p)
  requires p |-> v
  ensures p |-> v + 1
{
  x := *p;
  *p := x + 1;
}
proc incrBoth(p, q)
  requires p |-> a * q |-> b
  ensures p |-> a + 1 * q |-> b + 1
{
  incr(p);
  incr(q);
}
// The same cell, twice?
proc incrTwice(r)
  requires r |-> c
  ensures r |-> c + 2
{
  incrBoth(r, r);
}
`, 'incrBoth'),
  sex('sep-lists', 'Lists', `
// Add a cell in front of a list.
proc push(x, k) returns y
  requires list(x)
  ensures list(y)
{
  y := new {val: k, next: x};
}
// Walk to the end of a list, without changing it.
proc length(x) returns n
  requires list(x)
  ensures list(x) * n >= 0
{
  n := 0;
  p := x;
  while p != null
    invariant lseg(x, p) * list(p) * n >= 0
  {
    p := p.next;
    n := n + 1;
  }
}
// Free every cell.
proc freeList(x)
  requires list(x)
  ensures emp
{
  p := x;
  while p != null
    invariant list(p)
  {
    t := p.next;
    free p;
    p := t;
  }
}
// Drop the first cell, and forget to free it.
proc dropHead(x) returns y
  requires list(x) * x != null
  ensures list(y)
{
  y := x.next;
}
`, 'length'),
  sex('sep-reverse', 'Reversing a list', `
// Reverse a list in place: turn each next pointer around.
proc reverse(x) returns y
  requires list(x)
  ensures list(y)
{
  p := x;
  y := null;
  while p != null
    invariant list(p) * list(y)
  {
    t := p.next;
    p.next := y;
    y := p;
    p := t;
  }
}
// The same, with the first two lines of the body swapped.
proc reverseBug(x) returns y
  requires list(x)
  ensures list(y)
{
  p := x;
  y := null;
  while p != null
    invariant list(p) * list(y)
  {
    p.next := y;
    t := p.next;
    y := p;
    p := t;
  }
}
`, 'reverse'),
];

export const sepExampleById = (id: string) => SEP_EXAMPLES.find((e) => e.id === id);

export const hoareExampleById = (id: string) => HOARE_EXAMPLES.find((e) => e.id === id);

export const ownExampleById = (id: string) => OWN_EXAMPLES.find((e) => e.id === id);

export const linExampleById = (id: string) => LIN_EXAMPLES.find((e) => e.id === id);

export const depExampleById = (id: string) => DEP_EXAMPLES.find((e) => e.id === id);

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

/** Propositions for the prover (chapter 6). `classical`: true classically, but not provable here. */
export const PROP_PUZZLES: { prop: string; name: string; classical?: boolean }[] = [
  { prop: 'A -> A', name: 'identity' },
  { prop: 'A -> B -> A', name: 'weakening' },
  { prop: 'A * B -> B * A', name: '∧ commutes' },
  { prop: 'A + B -> B + A', name: '∨ commutes' },
  { prop: '(A -> B) -> (B -> C) -> A -> C', name: 'syllogism' },
  { prop: '(A * B -> C) -> A -> B -> C', name: 'currying' },
  { prop: '(A -> B -> C) -> A * B -> C', name: 'uncurrying' },
  { prop: '(A -> B) -> ~B -> ~A', name: 'contraposition' },
  { prop: 'A -> ~~A', name: 'double negation introduction' },
  { prop: 'A * ~A -> B', name: 'explosion' },
  { prop: '~~~A -> ~A', name: 'triple negation' },
  { prop: '(A + B -> C) -> (A -> C) * (B -> C)', name: 'cases' },
  { prop: 'A * (B + C) -> A * B + A * C', name: 'distributivity' },
  { prop: '~(A + B) -> ~A * ~B', name: 'De Morgan' },
  { prop: '~A + ~B -> ~(A * B)', name: 'De Morgan, the easy converse' },
  { prop: '~~(A + ~A)', name: 'excluded middle, doubly negated' },
  { prop: 'A + ~A', name: 'excluded middle', classical: true },
  { prop: '~~A -> A', name: 'double negation elimination', classical: true },
  { prop: '((A -> B) -> A) -> A', name: "Peirce's law", classical: true },
  { prop: '~(A * B) -> ~A + ~B', name: 'De Morgan, the hard converse', classical: true },
];

// ---------- chapter 27: session types ----------

export interface SessExample { id: string; title: string; source: string; proc?: string }
const ssx = (id: string, title: string, source: string, proc?: string): SessExample =>
  ({ id, title, source: source.trim() + '\n', ...(proc ? { proc } : {}) });

const CALC = `type Calc = &{add: ?Int. ?Int. !Int. end, neg: ?Int. !Int. end, quit: end};

// The server follows Calc: it waits for a choice, then does what the choice says.
proc server(c : Calc) {
  offer c {
    add => {
      x := recv c;
      y := recv c;
      send c x + y;
      close c;
    }
    neg => {
      x := recv c;
      send c 0 - x;
      close c;
    }
    quit => {
      close c;
    }
  }
}`;

export const SESS_EXAMPLES: SessExample[] = [
  ssx('sess-calc', 'A calculator', `
// A server that adds or negates numbers, and a client.
${CALC}

// The client follows dual Calc: it makes the choice, sends, then receives.
proc client(c : dual Calc) {
  select c add;
  send c 2;
  send c 3;
  r := recv c;
  print r;
  close c;
}

proc main() {
  new (a, b) : Calc;
  spawn server(a);
  client(b);
}
`, 'client'),
  ssx('sess-bugs', 'Clients that break the protocol', `
// Each client gets one thing wrong. The server is the one of the first example.
${CALC}

proc tooEarly(c : dual Calc) {
  select c add;
  r := recv c;
  close c;
}

proc notANumber(c : dual Calc) {
  select c neg;
  send c true;
  r := recv c;
  close c;
}

proc noSuchChoice(c : dual Calc) {
  select c mul;
  close c;
}

proc leaves(c : dual Calc) {
  select c neg;
  send c 7;
}

proc twice(c : dual Calc) {
  select c quit;
  close c;
  select c quit;
}
`, 'tooEarly'),
  ssx('sess-wrong', 'Running a wrong program', `
// The type checker rejects this client. Run it anyway: the server
// negates one number and closes, and the second number is never read.
${CALC}

proc client(c : dual Calc) {
  select c neg;
  send c 3;
  send c 4;
  r := recv c;
  close c;
}

proc main() {
  new (a, b) : Calc;
  spawn server(a);
  client(b);
}
`, 'client'),
  ssx('sess-loop', 'A protocol that loops', `
// Sum is recursive: the client sends numbers, as many as it likes,
// then asks for the total.
type Sum = &{next: ?Int. Sum, total: !Int. end};

proc adder(c : Sum, acc : Int) {
  offer c {
    next => {
      x := recv c;
      adder(c, acc + x);
    }
    total => {
      send c acc;
      close c;
    }
  }
}

// Sends i, i + 1, …, n, then asks for the total.
proc count(c : dual Sum, i : Int, n : Int) {
  if i <= n {
    select c next;
    send c i;
    count(c, i + 1, n);
  } else {
    select c total;
    t := recv c;
    print t;
    close c;
  }
}

proc main() {
  new (a, b) : Sum;
  spawn adder(a, 0);
  count(b, 1, 4);
}
`, 'adder'),
  ssx('sess-deadlock', 'A deadlock', `
// Two channels between the same two processes. Each process waits
// on one channel before sending on the other: both wait forever.
proc left(a : ?Int. end, d : !Int. end) {
  x := recv a;
  send d x + 1;
  close a;
  close d;
}

proc right(b : !Int. end, c : ?Int. end) {
  y := recv c;
  send b y + 1;
  close b;
  close c;
}

proc main() {
  new (a, b) : ?Int. end;
  new (c, d) : ?Int. end;
  spawn left(a, d);
  right(b, c);
}
`, 'main'),
  ssx('sess-false-alarm', 'Two channels, no deadlock', `
// Two channels between the same two processes, used in the same order
// by both: this program never deadlocks. The tree check rejects it anyway.
proc ping(a : !Int. end, d : ?Int. end) {
  send a 1;
  x := recv d;
  print x;
  close a;
  close d;
}

proc pong(b : ?Int. end, c : !Int. end) {
  y := recv b;
  send c y + 1;
  close b;
  close c;
}

proc main() {
  new (a, b) : !Int. end;
  new (c, d) : !Int. end;
  spawn ping(a, d);
  pong(b, c);
}
`, 'main'),
  ssx('sess-pipeline', 'A pipeline', `
// Three processes in a line: a producer, a doubler in the middle, and
// a consumer. Each channel joins two of them: a tree.
type Nums = +{more: !Int. Nums, done: end};

proc produce(out : Nums, i : Int) {
  if i <= 3 {
    select out more;
    send out i;
    produce(out, i + 1);
  } else {
    select out done;
    close out;
  }
}

proc double(inp : dual Nums, out : Nums) {
  offer inp {
    more => {
      x := recv inp;
      select out more;
      send out 2 * x;
      double(inp, out);
    }
    done => {
      close inp;
      select out done;
      close out;
    }
  }
}

proc consume(inp : dual Nums) {
  offer inp {
    more => {
      x := recv inp;
      print x;
      consume(inp);
    }
    done => {
      close inp;
    }
  }
}

proc main() {
  new (p, q) : Nums;
  new (r, s) : Nums;
  spawn produce(p, 1);
  spawn double(q, r);
  consume(s);
}
`, 'double'),
];

export const sessExampleById = (id: string) => SESS_EXAMPLES.find((e) => e.id === id);
