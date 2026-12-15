# Learn Type Theory

An interactive course on type systems and type theory for programmers: from
"why types?" through the λ-calculus, polymorphism and Curry–Howard, to dependent
types, linear types and separation logic.

You build the type checker one language at a time. Each chapter's widgets run
that chapter's real implementation in the browser: step through evaluations,
compare evaluation strategies, type-check programs, and build typing derivations
yourself. See [PLAN.md](PLAN.md) for the full curriculum and design.

## Status

| # | Chapter | Status |
|---|---------|--------|
| 1 | Why types? | ✅ |
| 2 | The untyped λ-calculus | ✅ |
| 3 | The simply typed λ-calculus | ✅ |
| 4 | Type safety | ✅ |
| 5 | Normalization | ✅ |
| 6 | Propositions as types | ✅ |
| 7 | Classical logic and control | ✅ |
| 8 | Type inference (Hindley–Milner) | ✅ |
| 9 | System F | ✅ |
| 10 | Parametricity | ✅ |
| 11 | Existential types | ✅ |
| 12 | Type operators and kinds | ✅ |
| 13 | Subtyping | ✅ |
| 14 | Recursive types | ✅ |
| 15 | Bidirectional type checking | ✅ |
| 16 | Types that depend on values | ✅ |
| 17 | The λ-cube and the Calculus of Constructions | ✅ |
| 18 | The logical framework | ✅ |
| 19 | Normalization by evaluation | ✅ |
| 20 | Inductive types | ✅ |
| 21 | Equality | ✅ |
| 22 | A tiny proof assistant | ✅ |
| 23 | Substructural types | ✅ |
| 24 | Ownership and borrowing | ✅ |
| 25–27 | Hoare logic … beyond | planned (see PLAN.md) |

## Development

Requires Node 22.23.4 or later.

```sh
npm install
npm run dev      # local site at http://localhost:4321/learn-tt/
npm test         # unit tests (vitest), including randomized type safety checks
npm run check    # type-check the library and browser scripts
npm run build    # static site in dist/
```

Pushing to `main` deploys to GitHub Pages (`.github/workflows/deploy.yml`).

## Layout

```
src/lib/              the languages, framework-free TypeScript with tests
  syntax.ts           terms and types, free variables, capture-avoiding substitution, α-equivalence
  parser.ts           lexer + parser; language levels arith / untyped / stlc / data / logic / control / ml / systemf / fomega / sub
  print.ts            pretty-printer with minimal parentheses
  eval.ts             small-step evaluation with named rules, four strategies, δ-steps
  church.ts           reading back Church numerals and booleans, de Bruijn indices
  typecheck.ts        type checking as derivation trees
  builder.ts          goal-directed derivation building (the rule game)
  bugs.ts             deliberately wrong rules for the "break it" game of chapter 4
  soundness.ts        progress and preservation checked along a run; random search and shrinking
  normalize.ts        every redex and its degree, Turing's measure, exploring all reduction orders
  prover.ts           proofs with holes, tactics, truth tables, G4ip provability, automatic proofs (also classical)
  cps.ts              the typed CPS transform (the double-negation translation)
  infer.ts            Hindley–Milner: equations, unification step by step, algorithm W, type schemes
  param.ts            free theorems and inhabitants of polymorphic types (chapter 10)
  exists.ts           encoding ∃ with ∀, and testing representation independence (chapter 11)
  kinds.ts            kinding, type normalization and equivalence, type steps (chapter 12)
  subtype.ts          subtyping derivations (kernel and full F<:), joins and meets, checking with subsumption (chapter 13)
  recursive.ts        μ-types: unfolding, contractiveness, equality of infinite trees by coinduction (chapter 14)
  bidi.ts             bidirectional checking with elaboration, and which annotations a program needs (chapter 15)
  consistency.ts      gradual typing: consistency and ground types (chapter 15)
  pi.ts               λΠ (chapter 16): one syntax for terms and types, normalization, a checker with conversion
  linear.ts           the linear λ-calculus (chapter 23): Γ ; Δ contexts, and a checker with or without weakening and contraction
  ownership.ts        a small Rust and its borrow checker (chapter 24): moves, loans, liveness, lifetimes as regions
  examples.ts         every example program used by the chapters
src/scripts/          browser widgets (custom elements)
  lab.ts              editor + Run / Strategies / Types / Derivation / de Bruijn / Safety / Normalize / CPS / Unify / Erase /
                      Free theorem / Inhabitants / Encode ∃ / Observe / Kinds / Type steps / Subtyping / Equivalence /
                      Annotations / Elaborate tabs
  safety.ts           the soundness grid of chapter 1
  rules.ts            the rule game of chapter 3
  breakit.ts          the "break it" game of chapters 4 and 13
  reduce.ts           the "any order" reduction widget of chapter 5
  prover.ts           the natural deduction prover of chapter 6
  deplab.ts           the Lab of the dependently typed languages (chapter 16 on): Types / Derivation / Conversion / Run
  linlab.ts           the Lab of the linear λ-calculus (chapter 23): Types / Derivation / Disciplines
  ownlab.ts           the Lab of the ownership language (chapter 24): Functions / Timeline
  tree.ts             derivation tree rendering
  editor.ts           CodeMirror setup
src/components/       Astro wrappers: Lab, DepLab, LinLab, OwnLab, SafetyGrid, RuleGame, BreakIt, Reduce, Prover, Insight, Exercise, Proof, Deeper, InTheCode
src/pages/chapters/   the chapters, in MDX
```
