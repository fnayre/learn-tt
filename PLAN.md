# Learn Type Theory: course plan

An interactive course on type systems and type theory for programmers, from "why
types?" to dependent types, linear types and separation logic. It follows the
format of [Learn Abstract Interpretation](https://github.com/yelouafi/learn-abstract-interpretation):
prose chapters in MDX, a tested TypeScript implementation in `src/lib`, and widgets
that run that implementation in the browser.

## The backbone

The course is held together by one idea: **you implement the type checker, one
language at a time**. Every chapter adds one feature to a family of small
languages that share a syntax, a parser, an evaluator and a derivation-tree
renderer. Each chapter's playground runs that chapter's real checker, so every
rule the text states is a rule the reader can poke at.

```
arith → untyped λ → STLC → STLC + data → HM → System F → Fω → λΠ → CoC → mini proof assistant
                       └──→ linear λ → ownership → Hoare logic → separation logic
```

Curry–Howard is the turning point. In Part II the playground starts showing
proof trees next to programs; from Part V on, the reader stops writing programs
and starts writing proofs, in the same editor, with the same checker.

## Audience and tone

- Programmers who know at least one typed language (TypeScript, Rust, Haskell,
  OCaml, Java…). No prior logic or PL theory is assumed.
- Every new formal notion is introduced through code first, then stated
  precisely in a **Math insight** box.
- Unlike the abstract interpretation course, proofs are part of the subject.
  Short proofs (or proof sketches) go in the text or in a "Why it's true"
  collapsible; long pen-and-paper proofs (type safety, logical relations) are
  given in full in collapsible sections. From Part II on, many proofs become
  programs the reader writes in the playground.
- Each chapter ends with exercises (solutions hidden) and a **Go deeper** box
  pointing to the books.

## Curriculum

Status: ✅ written · 🚧 in progress · ⬜ planned

### Part I · Foundations

| # | Chapter | Language | Key ideas | Status |
|---|---------|----------|-----------|--------|
| 1 | Why types? | arith (booleans + naturals) | small-step semantics, stuck terms, a first type system, soundness vs completeness, false alarms, Rice's theorem, "well-typed programs don't go wrong" | ✅ |
| 2 | The untyped λ-calculus | untyped λ | syntax, α-equivalence, capture-avoiding substitution, β-reduction, evaluation strategies, Church encodings, Y combinator, confluence (Church–Rosser), de Bruijn indices | ✅ |
| 3 | The simply typed λ-calculus | STLC + Bool/Nat | judgments, contexts, inference rules, derivation trees, building derivations goal-first, uniqueness of types, inversion, why `λx. x x` has no type | ✅ |
| 4 | Type safety | STLC + data | progress and preservation, canonical forms, substitution lemma; unit, pairs, sums, records, `let`, `fix`; how adding a feature (or an unsound rule) breaks safety | ✅ |
| 5 | Normalization | STLC | every well-typed STLC term terminates; why naive induction fails; Tait's method and logical relations; `fix` breaks it | ✅ |

### Part II · Logic

| # | Chapter | Language | Key ideas | Status |
|---|---------|----------|-----------|--------|
| 6 | Propositions as types | STLC + products/sums/empty | natural deduction, proof trees ≅ derivations, ∧ ∨ → ⊥ as types, proof normalization = β-reduction, intuitionistic logic, BHK interpretation | ✅ |
| 7 | Classical logic and control | STLC + `callcc` | Peirce's law as the type of `call/cc`, double-negation translation = CPS, λμ in a nutshell | ✅ |

### Part III · Polymorphism and abstraction

| # | Chapter | Language | Key ideas | Status |
|---|---------|----------|-----------|--------|
| 8 | Type inference (Hindley–Milner) | ML core | constraints, unification, let-polymorphism, algorithm W (short: the abstract interpretation course covers it at length) | ✅ |
| 9 | System F | System F | ∀ types, type abstraction/application, typed Church encodings, impredicativity, undecidability of inference, second-order logic | ✅ |
| 10 | Parametricity | System F | relational interpretation of types, "Theorems for free!", free theorems derived from signatures | ✅ |
| 11 | Existential types | System F + ∃ | abstract data types, modules and interfaces, information hiding, encoding ∃ with ∀ | ✅ |
| 12 | Type operators and kinds | Fω | type-level functions, kinds, a λ-calculus one level up, type equivalence by normalization, type-level computation, higher-kinded polymorphism (functors), abstract type operators, Leibniz equality | ✅ |

### Part IV · Type systems in practice

| # | Chapter | Language | Key ideas | Status |
|---|---------|----------|-----------|--------|
| 13 | Subtyping | STLC + records + <: | subsumption, width/depth subtyping, variance, arrays and mutability, why TypeScript is deliberately unsound, bounded quantification | ✅ |
| 14 | Recursive types | STLC + μ | lists and trees, iso- vs equi-recursive types, typing the Y combinator again, coinduction in one page | ✅ |
| 15 | Bidirectional type checking | STLC + annotations | checking vs synthesis, where annotations are needed, how real checkers are written; teaser: gradual typing | ✅ |

### Part V · Dependent types

| # | Chapter | Language | Key ideas | Status |
|---|---------|----------|-----------|--------|
| 16 | Types that depend on values | λΠ | one syntax for terms and types, Π and Σ types, the conversion rule, type families computed by recursion, vectors with a length, dependent recursion as induction, predicate logic as types (∀ and ∃), proofs by computation and by induction, the cube's Π rules | ✅ |
| 17 | The λ-cube and the Calculus of Constructions | CoC | the cube as one Π rule with four instances (pure type systems), the eight corners checked side by side, CoC's six rules, impredicativity, impredicative encodings of data, higher-order logic and the logic cube, Leibniz equality of values, induction as a function, what encodings can't do (induction, large elimination, strong ∃), `Type : Type` and Girard's paradox, universes, normalization and consistency | ✅ |
| 18 | The logical framework | LF | λP with nothing built in, signatures, judgments as types, functions as relations, higher-order abstract syntax, hypothetical judgments, adequacy and canonical forms, exotic terms, metatheorems as relations (Twelf), preservation case by case, HOAS versus positivity, Twelf, Beluga and Abella | ✅ |
| 19 | Normalization by evaluation | λP | computing with unknown variables, neutral (stuck) terms, weak head normal form, the conversion algorithm (compare heads, recurse), η for functions and pairs, η that needs types, NbE: evaluation into values with closures and neutral values, read-back, equality on values, de Bruijn levels | ✅ |
| 20 | Inductive types | CoC + inductives | data declarations, constructors and eliminators (the induction principle as a type), ι-reduction, recursion and induction as one eliminator, parameters and indices (inductive families), inductive predicates, large elimination, old types (Bool, Empty, sums, Σ) as declarations, structural recursion and pattern matching, positivity (and why LF doesn't need it), `unsafe data` and a proof of Empty, no types stored in constructors | ✅ |
| 21 | Equality | CoC + inductives | the identity type as an inductive family, refl and proofs by computation, J (based path induction) and its ι rule, sym/trans/cong/transport, propositional vs definitional equality, equality reflection and extensional type theory, rewriting types with proofs (plus n 0 = n, vectors), transport hell, no confusion and injectivity of constructors, Leibniz equality vs the identity type, proofs about proofs, K and UIP (Hofmann–Streicher, Hedberg), a glimpse of HoTT and univalence, funext as an axiom and lost canonicity, cubical and observational type theory | ✅ |
| 22 | A tiny proof assistant (capstone) | CoC + inductives + holes; CCω | holes and goals, refining a proof, bidirectional checking with dependent types (where goals come from), unknowns and unification, implicit arguments, Miller patterns and J's motive found by unification, postponed equations, when the inferred motive is wrong, universes (Type : Type1 : …, cumulativity, impredicative Type, predicative levels above), an equation between types, theorems about lists; going further: undecidability of higher-order unification, elaborator and kernel (de Bruijn criterion), tactics, universe polymorphism, pattern matching | ✅ |

### Part VI · Resources and the heap

| # | Chapter | Language | Key ideas | Status |
|---|---------|----------|-----------|--------|
| 23 | Substructural types | linear λ | structural rules (weakening, contraction, exchange) and where the STLC uses them, linear, affine and relevant types, context splitting, resources (files: leaks and double use), multiplicative and additive connectives (⊗ vs &, ⊕), ! and Γ ; Δ contexts, Girard's translation A → B = !A ⊸ B, linear logic (⊗ & ⊕ ⊸ !, and ⅋ ? ⊥ in classical linear logic), updates in place, Rust, Linear Haskell, Idris 2, Move; ordered types and the Lambek calculus | ✅ |
| 24 | Ownership and borrowing | a small Rust (moves, `&`, `&mut`, lifetimes) | ownership as affine types, moves and drops, Copy types, flow-sensitive contexts, shared and mutable borrows, loans, one writer or many readers, iterator invalidation, liveness and non-lexical lifetimes, dangling references, lifetimes as regions, lifetime parameters and what a call's result borrows from, checking a body against its signature, lifetime elision, reborrowing, drop flags, region-based memory management (Tofte–Talpin, Cyclone), lifetimes and variance, Polonius, RustBelt | ✅ |
| 25 | Hoare logic | a small While language (integers, `if`, `while`, `assert`, procedures with `requires`/`ensures`) | Hoare triples, partial correctness, `old(x)`, the assignment axiom and why it runs backward, sequence and consequence, weakest preconditions (Dijkstra), verification conditions, proof outlines, conditionals, loop invariants (entry, preservation, exit), invariants as induction, too-weak invariants and unreachable counterexamples, finding invariants, variants and total correctness, carrying the precondition into the loop, Fourier–Motzkin and SMT solvers, soundness and relative completeness (Cook), refinement types and Hoare Type Theory, aliasing breaks the assignment axiom | ✅ |
| 26 | Separation logic | imperative + heap | `*` and the frame rule, heap diagrams, verifying in-place list reversal, connection to linear types | ✅ |
| 27 | Beyond | processes with session types (`send`, `recv`, `select`, `offer`, `close`, `new`, `spawn`); Fω for monads | effects and monads (the state monad in Fω, monad laws), algebraic effects and handlers, effect systems; session types, duality, checking a protocol step by step, linearity of channel ends, recursive protocols and coinductive equality, what goes wrong without types, session types as linear logic (⊗ ⅋ ⊕ &, cut), deadlock and the tree condition, why a tree can't deadlock, false alarms, multiparty session types; quantitative type theory (0, 1, ω, erasure, semirings, Idris 2, Linear Haskell, graded types); Iris (ghost state, invariants, step-indexing and later, semantic typing, RustBelt, Actris); where to go next | ✅ |

## Implementation

### Stack

Same as the abstract interpretation course: Astro + MDX, KaTeX for math,
CodeMirror 6 for editors, Vitest for tests, deployed to GitHub Pages.
Widgets are framework-free custom elements in `src/scripts`.

### The language family (`src/lib`)

One surface syntax, one AST, restricted by a **language level**. Each level
enables a set of constructs and a set of typing rules.

- `syntax.ts`: terms and types, free variables, α-equivalence,
  capture-avoiding substitution.
- `parser.ts`: lexer + recursive-descent parser for programs (top-level
  definitions and a final expression), terms and types.
- `print.ts`: pretty-printer with minimal parentheses, numeral sugar.
- `eval.ts`: small-step reduction with named rules (`E-AppAbs`, `E-IfTrue`…),
  four strategies (call-by-value, call-by-name, normal order, applicative
  order), lazy unfolding of definitions (δ-steps), stuck-term detection.
- `church.ts`: decoding Church numerals and booleans, matching normal forms
  against definitions.
- `debruijn.ts`: de Bruijn indices.
- `typecheck.ts`: type checking as **derivation trees**, with errors located
  at the failing node.
- `builder.ts`: goal-directed derivation building (the rule game of chapter 3).
- `bugs.ts`, `soundness.ts`: deliberately wrong rules, checking progress and
  preservation along a run, and random search for counterexamples (chapter 4).
- `normalize.ts`: all redexes with their degrees, Turing's measure, exploring
  every reduction order (chapter 5).
- `infer.ts`: Hindley–Milner (chapter 8): constraint generation, unification
  step by step, algorithm W with type schemes and derivations.
- `kinds.ts`: Fω (chapter 12): kinding derivations, type normalization (δ and
  β), type equivalence, normalization one step at a time, and folding types
  back into the program's definitions for display.
- `subtype.ts`: subtyping (chapter 13): algorithmic subtyping derivations (records,
  functions, invariant references, kernel or full F<:), joins and meets, and a checker that
  shows each use of subsumption as a T-Sub node. `eval.ts` gains a store for references.
- `recursive.ts`: recursive types (chapter 14): unfolding, contractiveness, and equality of
  equi-recursive types as infinite trees (a coinductive derivation, with assumptions that close
  cycles). `typecheck.ts` gains T-Fold and T-Unfold, and an iso- or equi-recursive mode.
- `bidi.ts`: bidirectional checking (chapter 15): `synth` and `check`, each derivation node with
  its mode and its elaborated term; which annotations a program needs; gradual typing with `?`,
  consistency (`consistency.ts`) and casts. `eval.ts` gains the cast rules and blame.
- `pi.ts`: λΠ (chapter 16), a language of its own, where terms and types share one syntax:
  parser, printer, capture-avoiding substitution, weak head and full normalization, a normal-order
  stepper, and a bidirectional checker whose derivations record each use of the conversion rule.
  Π over values only (the λP corner); `natrec` and `if` may return types and may be dependent when
  they look at a variable. `fold` folds definitions back into computed types, for display.
  Chapter 17 parameterizes the checker by a corner of the λ-cube (which Π rules (s₁, s₂) it has,
  and whether `Type : Type`): the default is λP, and λC is the Calculus of Constructions.
  Chapter 18 adds LF, λP with nothing built in (no `Nat`, `Bool`, `natrec`, `if` or Σ).
- `nbe.ts`: deciding definitional equality (chapter 19): the conversion algorithm on terms (whnf, compare heads, recurse, η), recorded as a derivation, which the checker of `pi.ts` uses for T-Conv; normalization by evaluation (values with closures and neutral values, read-back) and the same algorithm on values.
- `inductive.ts`: inductive types (chapter 20): the eliminator of a data declaration (its type, built from the constructors), ι-reduction, and the strict positivity check. `pi.ts` parses `data` declarations into constants that carry their declaration, checks them, computes ι in `whnf` and the stepper, and allows large elimination; `nbe.ts` handles constructors and eliminators in the conversion algorithm and in NbE.
- Chapter 21 needs no new checker code: the identity type is an ordinary data declaration, and J is its generated eliminator. Its tests are in `equality.test.ts`.
- `elab.ts`: a tiny proof assistant (chapter 22): unknowns (metavariables) with their context and type, and unification: the conversion algorithm plus solving an unknown applied to distinct variables (Miller's patterns), with every other equation with an unknown reported as stuck. `pi.ts` turns `_` and `?` into unknowns, inserts implicit arguments (`{x : A}` binders, `f {a}`), postpones stuck equations and tries them again, reports goals, records each judgment's mode and each item's elaborated term, and adds CCω, a corner with universes `Type : Type1 : Type2 …` and cumulativity. Its tests are in `proof.test.ts`.
- `linear.ts`: the linear λ-calculus (chapter 23), a language of its own: ⊸, ⊗, Unit, &, ⊕, ! and Bool, atomic types, and axioms. Contexts are Γ ; Δ (unrestricted ; linear). The checker is parameterized by a discipline, which structural rules it allows (linear, affine, relevant, unrestricted); each premise's Δ is the linear variables its term uses, rules split it or share it, and each use of Weakening or Contraction is a node of the derivation.
- `ownership.ts`: a small Rust-like language and its borrow checker (chapter 24), a language of its own: owned atomic types, Copy types, `&` and `&mut` references, lifetime parameters and elision. Each function body is lowered to a control-flow graph, one action per point; liveness is computed backward and each variable's state (moved, maybe moved, the loans it holds) forward, NLL style, and each action is checked against the loans live at its point. A call's result holds the loans of the arguments that share a lifetime with it.
- `hoare.ts`: a small While language with Hoare-logic annotations (chapter 25): procedures with `requires`/`ensures` and `old(x)`, loops with `invariant` and `decreases`, `assert`. Weakest preconditions computed backward give a proof outline and verification conditions, split into goals tagged with what they check. Goals are decided by polynomial normalization, equality substitution and Fourier–Motzkin with integer rounding (products are atoms); otherwise a search over small integers looks for a counterexample. An interpreter runs a procedure and checks its annotations.
- `seplogic.ts`: separation logic (chapter 26), a language of its own: cells with one value or named fields, `new`, `free`, procedure calls, and assertions with points-to, `*`, `list`/`lseg` and pure facts. Each procedure is run forward on symbolic heaps (Smallfoot style): reads, writes and frees must find their cell (unfolding a list segment if needed), calls and loop entries go through an entailment prover that matches atoms, folds cells into segments and returns the leftover as the frame, and the end must match the postcondition with nothing left over (leaks). Pure facts are decided by union–find, then by chapter 25's prover.
- `sessions.ts`: session types (chapter 27), a language of its own: procedures whose parameters are channel ends, `new`, `spawn`, `send`, `recv`, `select`, `offer`, `close`. Protocols with duality, names that unfold (recursion) and coinductive equality. The checker follows the protocol left on each end after each statement (one row per statement), with linearity (every end closed or given away, never used after); in tree mode it also checks Wadler's CP condition (no process holds both ends of a channel when it uses one, a spawn shares at most one channel with its parent). An interpreter runs `main` with one queue per end and a fixed scheduler, and reports protocol errors at run time, leftovers and deadlocks.
- `lf.ts`: canonical forms of LF (chapter 18): a search that runs a signature as a logic
  program, Twelf style (unification for the parameters that appear in the goal, search for the
  premises), and lists the canonical terms of a type by size. Every result is checked again.

Later levels will add modules next to these (`unify.ts`, `systemf.ts`,
`linear.ts`, `seplogic.ts`…) rather than growing one checker.

### Widgets

| Widget | Chapters | What it does |
|--------|----------|--------------|
| Lab | all | editor + tabs: **Run** (stepper with rule names and the redex highlighted), **Strategies** (compare evaluation orders), **Types** (types of definitions, errors), **Derivation** (proof tree), **Erase** (chapter 9: the program without its types), **Free theorem** and **Inhabitants** (chapter 10), **Encode ∃** (chapter 11: the program with ∃ encoded by ∀) and **Observe** (chapter 11: random clients try to tell packages apart), **Kinds** (chapter 12: the kind of each type definition, and its kinding derivation) and **Type steps** (chapter 12: types normalized one δ- or β-step at a time), **Subtyping** (chapter 13: every use of subsumption with its derivation, and any question S <: T, with the kernel or full F<: rule, plus joins and meets), **Equivalence** and **Erase fold** (chapter 14: the equivalences of equi-recursive types with their coinductive derivations, any question S ≡ T with both types unrolled, and the program without fold and unfold; a menu switches between iso- and equi-recursive types), **Annotations** and **Elaborate** (chapter 15: which annotations are needed, a program with as few as possible, and the fully annotated program the checker elaborates, with its casts) |
| SafetyGrid | 1 | sorts programs into "goes wrong?" × "accepted?", showing soundness and false alarms |
| RuleGame | 3 | build a typing derivation goal-first by picking rules |
| DepLab | 16+ | the Lab of the dependently typed languages: **Types** (with what each type computes to), **Derivation**, **Conversion** (each place the checker compared types by computing, with both computations step by step), **Run**, and from chapter 17 a menu for the corner of the λ-cube and **Cube** (the program checked in all eight corners and λ*, item by item), and from chapter 18 LF in the menu and **Canonical forms** (the canonical terms of the program's last line, a type, by size), and from chapter 19 **Equality** (each comparison of the conversion algorithm as a derivation of A ≡ B, or where it found two different heads) and **NbE** (the last line evaluated to a value, with closures and neutral values, then read back), and from chapter 20 data declarations (the Types tab lists each one's constructors and eliminator, and the Derivation tab the formation of each constructor's type) |
| ProofProgram | 6+ | a proof tree and its λ-term side by side; normalizing one normalizes the other |
| BreakIt | 4, 13 | add an unsound rule and find a well-typed program that gets stuck, or let random search (with shrinking) find one |
| Reduce | 5 | reduce any redex, anywhere; Turing's measure; explore every reduction order |
| Lab Unify tab | 8 | the equations of a term and unification one rule at a time |
| DepLab Goals and Elaborate tabs | 22 | each open goal with its context and its type (as written and computed); each item's elaborated term, with its unknowns, their solutions and the equations that solved them, in order; and, with `modes`, ⇒ and ⇐ in the Derivation tab |
| LinLab | 23 | the Lab of the linear λ-calculus: **Types**, **Derivation** (contexts split between premises, Weakening and Contraction nodes) and **Disciplines** (the program checked as linear, affine, relevant and unrestricted types, item by item), with a menu for the discipline |
| OwnLab | 24 | the Lab of the ownership language: **Functions** (each function checked by the borrow checker, with its signature after lifetime elision) and **Timeline** (one row per statement: what it does, each variable's state after it, and the rows where each loan is live, its region) |
| SessLab | 27 | the Lab of session types: **Procedures** (each procedure checked, with each named protocol, its dual and its reading in linear logic), **Protocol steps** (one row per statement, with the protocol left on each channel end) and **Run** (one column per process, one row per event, deadlocks and leftovers), with a menu to add the tree check |
| SepLab | 26 | the Lab of separation logic: **Verification** (each procedure's memory faults, leaks and failed assertions, with the symbolic heap and what the prover matched) and **Heaps** (the symbolic heap after each statement, as a formula and as boxes and arrows, one box per separate part, with frames greyed out) |

### Conventions

- Rules are named as in Pierce's *Types and Programming Languages*
  (`T-App`, `E-AppAbs`…) so readers can cross-reference.
- Prose never depends on file or function names; those go in "In the code"
  boxes.
- Every example program used in a chapter lives in `src/lib/examples.ts` and is
  tested.

## Books

- Benjamin C. Pierce, *Types and Programming Languages* (MIT Press, 2002), the main reference for Parts I, III and IV
- Robert Harper, *Practical Foundations for Programming Languages* (2nd ed., 2016)
- Morten Heine Sørensen & Paweł Urzyczyn, *Lectures on the Curry–Howard Isomorphism* (2006), Part II
- Philip Wadler, *Propositions as Types* (CACM, 2015)
- Benjamin C. Pierce (ed.), *Advanced Topics in Types and Programming Languages* (2005), Parts IV and VI
- *The HoTT Book* (2013), chapter 20
- Peter O'Hearn, *Separation Logic* (CACM, 2019); John Reynolds, *Separation Logic: A Logic for Shared Mutable Data Structures* (LICS 2002)
- Software Foundations, volumes 1–2 (Pierce et al.), for mechanized versions of the proofs
