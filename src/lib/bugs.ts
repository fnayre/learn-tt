// Deliberately wrong rules, for the "break it" game of chapter 4.
//
// Each bug changes one typing rule or one evaluation rule. Most of them break type
// safety: some well-typed program then gets stuck, or changes type as it runs.
// A few look wrong but are harmless. The checker (`typecheck.ts`) and the evaluator
// (`eval.ts`) take a set of bugs to enable.

export type BugId =
  | 'if-then-type'
  | 'pred-any'
  | 'app-unchecked'
  | 'case-swap-binding'
  | 'fix-any'
  | 'no-pred-zero'
  | 'fst-returns-snd'
  | 'if-swapped'
  | 'app-by-name';

export type Bugs = ReadonlySet<BugId>;
export const NO_BUGS: Bugs = new Set();

export interface Bug {
  id: BugId;
  /** Which rule changes. */
  rule: string;
  kind: 'typing' | 'evaluation';
  /** The modified rule, in KaTeX. */
  tex: string;
  /** In words. */
  description: string;
  /** Does type safety still hold with this bug? */
  safe: boolean;
  /** For unsafe bugs: a well-typed program that goes wrong, and which theorem fails first. */
  counterexample?: string;
  breaks?: 'progress' | 'preservation';
  /** Why it breaks (or why it doesn't), shown after the player gives up or wins. */
  explanation: string;
}

export const BUGS: Bug[] = [
  {
    id: 'if-then-type',
    rule: 'T-If',
    kind: 'typing',
    tex: String.raw`\dfrac{\Gamma \vdash t_1 : \mathsf{Bool} \quad \Gamma \vdash t_2 : T \quad \Gamma \vdash t_3 : T'}{\Gamma \vdash \mathsf{if}\ t_1\ \mathsf{then}\ t_2\ \mathsf{else}\ t_3 : T}`,
    description: 'The branches no longer need the same type: the if takes the type of its then branch.',
    safe: false,
    counterexample: 'succ (if false then 0 else true)',
    breaks: 'preservation',
    explanation: 'Preservation fails in the case of E-IfFalse: the if has the type of t₂, but it steps to t₃, which has another type. The next step is then stuck.',
  },
  {
    id: 'pred-any',
    rule: 'T-Pred',
    kind: 'typing',
    tex: String.raw`\dfrac{\Gamma \vdash t : T}{\Gamma \vdash \mathsf{pred}\ t : \mathsf{Nat}}`,
    description: 'pred accepts an argument of any type.',
    safe: false,
    counterexample: 'pred true',
    breaks: 'progress',
    explanation: 'Progress fails in the case of T-Pred: the argument is a value, but the canonical forms lemma no longer says it is a numeral, so neither E-PredZero nor E-PredSucc applies.',
  },
  {
    id: 'app-unchecked',
    rule: 'T-App',
    kind: 'typing',
    tex: String.raw`\dfrac{\Gamma \vdash t_1 : T_1 \to T_2 \quad \Gamma \vdash t_2 : T_1'}{\Gamma \vdash t_1\ t_2 : T_2}`,
    description: 'The argument must be well typed, but its type is not compared with the parameter’s.',
    safe: false,
    counterexample: '(\\x:Nat. succ x) true',
    breaks: 'preservation',
    explanation: 'Preservation fails in the case of E-AppAbs: the substitution lemma needs the argument to have the parameter’s type. Substituting true for x:Nat gives succ true, which has no type and is stuck.',
  },
  {
    id: 'case-swap-binding',
    rule: 'T-Case',
    kind: 'typing',
    tex: String.raw`\dfrac{\Gamma \vdash t_0 : T_1 + T_2 \quad \Gamma, x{:}T_1 \vdash t_1 : T \quad \Gamma, y{:}{\color{red}T_1} \vdash t_2 : T}{\Gamma \vdash \mathsf{case}\ t_0\ \mathsf{of}\ \mathsf{inl}\ x \Rightarrow t_1 \mid \mathsf{inr}\ y \Rightarrow t_2 : T}`,
    description: 'In the inr branch, the variable gets the type of the left side of the sum.',
    safe: false,
    counterexample: 'case inr true as Nat + Bool of inl x => x | inr y => succ y',
    breaks: 'preservation',
    explanation: 'Preservation fails in the case of E-CaseInr: the value inside inr has type T₂, but the branch was checked assuming y : T₁. The substitution lemma doesn’t apply.',
  },
  {
    id: 'fix-any',
    rule: 'T-Fix',
    kind: 'typing',
    tex: String.raw`\dfrac{\Gamma \vdash t : T_1 \to T_2}{\Gamma \vdash \mathsf{fix}\ t : T_2}`,
    description: 'fix accepts any function, not only one from a type to itself.',
    safe: false,
    counterexample: 'succ ((fix (\\f:Nat. \\y:Bool. f)) true)',
    breaks: 'preservation',
    explanation: 'Preservation fails in the case of E-FixBeta: fix (λx:T₁. t) steps to [x ↦ fix (λx:T₁. t)] t, which substitutes a term of type T₂ for a variable of type T₁.',
  },
  {
    id: 'no-pred-zero',
    rule: 'E-PredZero',
    kind: 'evaluation',
    tex: String.raw`\textsf{(removed)}\quad \mathsf{pred}\ 0 \longrightarrow 0`,
    description: 'The rule for pred 0 is removed.',
    safe: false,
    counterexample: 'pred 0',
    breaks: 'progress',
    explanation: 'Progress fails in the case of T-Pred: its argument is a numeral by canonical forms, and when it is 0 no rule applies anymore.',
  },
  {
    id: 'fst-returns-snd',
    rule: 'E-PairBeta1',
    kind: 'evaluation',
    tex: String.raw`\mathsf{fst}\ (v_1, v_2) \longrightarrow {\color{red}v_2}`,
    description: 'fst returns the second component.',
    safe: false,
    counterexample: 'succ (fst (0, true))',
    breaks: 'preservation',
    explanation: 'Preservation fails in the case of E-PairBeta1: fst (v₁, v₂) has the type of v₁, but steps to v₂. Pairs whose components have the same type hide the bug.',
  },
  {
    id: 'if-swapped',
    rule: 'E-IfTrue, E-IfFalse',
    kind: 'evaluation',
    tex: String.raw`\mathsf{if\ true\ then}\ t_2\ \mathsf{else}\ t_3 \longrightarrow {\color{red}t_3} \qquad \mathsf{if\ false\ then}\ t_2\ \mathsf{else}\ t_3 \longrightarrow {\color{red}t_2}`,
    description: 'if takes the wrong branch.',
    safe: true,
    explanation: 'Still safe. T-If gives both branches the same type, so whichever branch is taken, preservation holds. Safety is not correctness: the language is wrong, but no program gets stuck.',
  },
  {
    id: 'app-by-name',
    rule: 'E-AppAbs',
    kind: 'evaluation',
    tex: String.raw`(\lambda x{:}T.\ t)\ {\color{red}t_2} \longrightarrow [x \mapsto t_2]\, t`,
    description: 'Arguments are passed unevaluated (call-by-name), instead of being evaluated first.',
    safe: true,
    explanation: 'Still safe. The substitution lemma works for any term of the right type, not only for values. Safety holds for call-by-name too; only which programs terminate, and how fast, changes.',
  },
];

export const bugById = (id: string) => BUGS.find((b) => b.id === id);
