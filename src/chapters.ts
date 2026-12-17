export interface Chapter {
  n: number;
  part: string;
  slug: string;
  title: string;
  blurb: string;
  ready: boolean;
}

const I = 'Foundations', II = 'Logic', III = 'Polymorphism and abstraction', IV = 'Type systems in practice', V = 'Dependent types', VI = 'Resources and the heap';

export const CHAPTERS: Chapter[] = [
  { n: 1, part: I, slug: '01-why', title: 'Why types?', blurb: 'A tiny language that can go wrong, a type system that predicts when it will, and the promise every type system makes: well-typed programs don’t go wrong.', ready: true },
  { n: 2, part: I, slug: '02-lambda', title: 'The untyped λ-calculus', blurb: 'Three constructs, and nothing else: functions, variables, application. Enough for booleans, numbers, pairs and recursion, and for programs that never stop.', ready: true },
  { n: 3, part: I, slug: '03-stlc', title: 'The simply typed λ-calculus', blurb: 'Types for functions: contexts, typing rules, and derivation trees you build yourself. What types forbid, and what that buys.', ready: true },
  { n: 4, part: I, slug: '04-safety', title: 'Type safety', blurb: 'Progress and preservation, proved. Products, sums, let and fix, and what happens to the proof when a rule is wrong.', ready: true },
  { n: 5, part: I, slug: '05-normalization', title: 'Normalization', blurb: 'Every well-typed STLC program terminates. Why the obvious proof fails, and logical relations, the technique that works.', ready: true },
  { n: 6, part: II, slug: '06-curry-howard', title: 'Propositions as types', blurb: 'Natural deduction is the STLC in disguise: proofs are programs, and simplifying a proof is running it.', ready: true },
  { n: 7, part: II, slug: '07-classical', title: 'Classical logic and control', blurb: 'call/cc has the type of Peirce’s law; the double-negation translation is the CPS transform.', ready: true },
  { n: 8, part: III, slug: '08-inference', title: 'Type inference', blurb: 'Hindley–Milner: types without annotations, by unification, and let-polymorphism.', ready: true },
  { n: 9, part: III, slug: '09-system-f', title: 'System F', blurb: 'Polymorphism as an explicit λ over types. Typed Church encodings, impredicativity, and why inference becomes undecidable.', ready: true },
  { n: 10, part: III, slug: '10-parametricity', title: 'Parametricity', blurb: 'A polymorphic function can’t inspect its type argument, so its type alone tells you what it does: theorems for free.', ready: true },
  { n: 11, part: III, slug: '11-existentials', title: 'Existential types', blurb: 'Abstract data types, modules and interfaces, and information hiding, as a quantifier.', ready: true },
  { n: 12, part: III, slug: '12-kinds', title: 'Type operators and kinds', blurb: 'Fω: functions from types to types, kinds to keep them in check, and a λ-calculus one level up.', ready: true },
  { n: 13, part: IV, slug: '13-subtyping', title: 'Subtyping', blurb: 'Subsumption, records, variance, and why TypeScript is unsound on purpose.', ready: true },
  { n: 14, part: IV, slug: '14-recursive', title: 'Recursive types', blurb: 'Lists and trees, μ-types, iso- versus equi-recursive types, and typing the Y combinator after all.', ready: true },
  { n: 15, part: IV, slug: '15-bidirectional', title: 'Bidirectional type checking', blurb: 'Checking and synthesis: how real type checkers are written, and where annotations are needed.', ready: true },
  { n: 16, part: V, slug: '16-pi-sigma', title: 'Types that depend on values', blurb: 'Π and Σ types, vectors that know their length, and predicate logic as types.', ready: true },
  { n: 17, part: V, slug: '17-coc', title: 'The λ-cube and the Calculus of Constructions', blurb: 'The λ-cube as one rule with four instances, the calculus at its top corner, data and logic from Π alone, and why Type can’t be a Type.', ready: true },
  { n: 18, part: V, slug: '18-lf', title: 'The logical framework', blurb: 'LF: λP with nothing built in, for describing other languages. Judgments as types, binders as functions, derivations as terms, and proofs about languages checked by a machine.', ready: true },
  { n: 19, part: V, slug: '19-nbe', title: 'Normalization by evaluation', blurb: 'How the checker computes with unknown variables, when a term is stuck, how it decides that two types are equal, η, and evaluating into values and reading them back.', ready: true },
  { n: 20, part: V, slug: '20-inductive', title: 'Inductive types', blurb: 'Declaring types by their constructors: eliminators, where recursion and induction are the same thing, inductive families, and the positivity check.', ready: true },
  { n: 21, part: V, slug: '21-equality', title: 'Equality', blurb: 'One declaration for equality of every type: refl, the eliminator J, transport to rewrite types with proofs, proofs about proofs, and a glimpse of homotopy type theory.', ready: true },
  { n: 22, part: V, slug: '22-proof-assistant', title: 'A tiny proof assistant', blurb: 'Holes and goals, bidirectional checking, implicit arguments and motives found by unification, and a tower of universes: proving theorems in the browser.', ready: true },
  { n: 23, part: VI, slug: '23-substructural', title: 'Substructural types', blurb: 'Types that count: drop weakening and contraction, and every variable is used exactly once. Linear and affine types for resources, two kinds of “and”, and linear logic.', ready: true },
  { n: 24, part: VI, slug: '24-ownership', title: 'Ownership and borrowing', blurb: 'Rust’s ownership as affine types, and a borrow checker: loans, one writer or many readers, and lifetimes as the regions where a loan is live.', ready: true },
  { n: 25, part: VI, slug: '25-hoare', title: 'Hoare logic', blurb: 'Proving what an imperative program computes: pre- and postconditions, assignment run backward, weakest preconditions, loop invariants and variants, and a verifier that finds counterexamples.', ready: true },
  { n: 26, part: VI, slug: '26-separation', title: 'Separation logic', blurb: 'Assertions that own memory: the separating conjunction, small axioms that rule out faults and leaks, the frame rule, list predicates, and a verifier that reverses a list in place.', ready: true },
  { n: 27, part: VI, slug: '27-beyond', title: 'Beyond', blurb: 'Effects as monads and handlers, session types that check protocols and a tree of processes that can’t deadlock, quantitative type theory, Iris, and where to go next.', ready: true },
];

export const PARTS = [...new Set(CHAPTERS.map((c) => c.part))];

/** The project's source code: the checkers, the site and the tests. */
export const REPO = 'https://github.com/fnayre/learn-tt';

export function url(path = '') {
  const base = import.meta.env.BASE_URL.replace(/\/$/, '');
  return `${base}/${path.replace(/^\//, '')}`;
}

export function chapterUrl(c: Chapter) {
  return url(`chapters/${c.slug}/`);
}
