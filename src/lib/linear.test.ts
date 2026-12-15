import { describe, expect, it } from 'vitest';
import { LIN_EXAMPLES, linExampleById } from './examples';
import {
  AFFINE, DISCIPLINES, LINEAR, RELEVANT, UNRESTRICTED, type Discipline, type LDeriv, checkLinearSource, parseTerm, parseType, printContext,
  printTerm, printType, rulesOf,
} from './linear';

const src = (id: string) => linExampleById(id)!.source;
/** Each item of a program: its name and its type, or ✗ and the error. */
const verdicts = (s: string, d: Discipline = LINEAR) =>
  Object.fromEntries(checkLinearSource(s, d).map((r) => [r.item.name ?? 'main', r.type ? printType(r.type) : `✗ ${r.error}`]));
/** Which disciplines accept the last item of a program. */
const acceptedBy = (s: string) => DISCIPLINES.filter((d) => checkLinearSource(s, d).at(-1)!.type).map((d) => d.name).join(' ');
const derivationOf = (s: string, name: string, d: Discipline = LINEAR) => checkLinearSource(s, d).find((r) => r.item.name === name)!.derivation!;
/** A derivation as lines: rule, context ⊢ term : type, indented by depth. */
const lines = (d: LDeriv, depth = 0): string[] => [
  `${'  '.repeat(depth)}${d.rule}${d.side ? ` [${d.side}]` : ''}: ${printContext(d.gamma, d.delta) || '·'} ⊢ ${printTerm(d.term)} : ${d.type ? printType(d.type) : '?'}`,
  ...d.premises.flatMap((p) => lines(p, depth + 1)),
];

describe('chapter 23: substructural types', () => {
  it('parses and prints types with the precedence ⊗ > & > ⊕ > ⊸', () => {
    expect(printType(parseType('A * B -o C'))).toBe('A ⊗ B ⊸ C');
    expect(printType(parseType('A * (B + C) -o A * B + A * C'))).toBe('A ⊗ (B ⊕ C) ⊸ (A ⊗ B) ⊕ (A ⊗ C)');
    expect(printType(parseType('(A -o B) -o A -o B'))).toBe('(A ⊸ B) ⊸ A ⊸ B');
    expect(printType(parseType('!(A -o A) & !A'))).toBe('!(A ⊸ A) & !A');
    expect(printType(parseType('A ⊗ B ⊸ B ⊗ A'))).toBe('A ⊗ B ⊸ B ⊗ A');
    expect(printTerm(parseTerm('\\p : A * B. let (a, b) = p in (b, a)'))).toBe('λp:A ⊗ B. let (a, b) = p in (b, a)');
    expect(printTerm(parseTerm('\\x : !A. let !y = x in (!y, !y)'))).toBe('λx:!A. let !y = x in (!y, !y)');
  });

  it('every example, in the four disciplines', () => {
    const table = (id: string) => Object.fromEntries(DISCIPLINES.map((d) => [d.name,
      checkLinearSource(src(id), d).filter((r) => r.item.kind !== 'axiom').map((r) => `${r.item.name}${r.type ? '' : '✗'}`).join(' ')]));
    expect(table('lin-first')).toEqual({
      linear: 'swap compose dup✗ kill✗', affine: 'swap compose dup✗ kill', relevant: 'swap compose dup kill✗', unrestricted: 'swap compose dup kill',
    });
    // the table of the section "Turning the rules back on"
    expect(table('lin-files')).toEqual({
      linear: 'good leak✗ useAfterClose✗ doubleClose✗', affine: 'good leak useAfterClose✗ doubleClose✗',
      relevant: 'good leak✗ useAfterClose doubleClose', unrestricted: 'good leak useAfterClose doubleClose',
    });
    expect(table('lin-with').linear).toBe('menu breakfast both cheat✗');
    expect(table('lin-with').relevant).toBe('menu breakfast both cheat');
    expect(table('lin-plus').linear).toBe('maybeWrite forget✗ finish');
    expect(table('lin-plus').affine).toBe('maybeWrite forget finish');
    expect(table('lin-plus').relevant).toBe('maybeWrite forget✗ finish');
    expect(table('lin-bang')).toEqual({
      linear: 'twice copy drop promote✗', affine: 'twice copy drop promote✗', relevant: 'twice copy drop promote✗', unrestricted: 'twice copy drop promote',
    });
    expect(table('lin-logic')).toEqual({
      linear: 'comm pick curry distrib contract✗ weaken✗', affine: 'comm pick curry distrib contract✗ weaken',
      relevant: 'comm pick curry distrib contract weaken✗', unrestricted: 'comm pick curry distrib contract weaken',
    });
    for (const e of LIN_EXAMPLES) expect(() => checkLinearSource(e.source)).not.toThrow();
  });

  it('the types and errors the chapter quotes', () => {
    expect(verdicts(src('lin-first'))).toEqual({
      swap: 'A ⊗ B ⊸ B ⊗ A',
      compose: '(B ⊸ C) ⊸ (A ⊸ B) ⊸ A ⊸ C',
      dup: "✗ x is used in both `x` and `x`: a linear variable can't be used twice (no contraction)",
      kill: '✗ y is never used in the body of the λ: a linear variable must be used (no weakening)',
    });
    const files = verdicts(src('lin-files'));
    expect(files.good).toBe('Unit');
    expect(files.leak).toBe('✗ f is never used after the let: a linear variable must be used (no weakening)');
    expect(files.useAfterClose).toBe("✗ f is used in both `close f` and `close (write f)`: a linear variable can't be used twice (no contraction)");
    expect(files.doubleClose).toBe("✗ f is used in both `close f` and `close f`: a linear variable can't be used twice (no contraction)");
    expect(verdicts(src('lin-with'))).toMatchObject({ menu: 'Coin ⊸ Coffee & Tea', breakfast: 'Coin ⊸ Coffee', both: 'Coin ⊸ Coin ⊸ Coffee ⊗ Tea' });
    expect(verdicts(src('lin-plus'))).toMatchObject({
      maybeWrite: 'Bool ⊸ File ⊸ Unit',
      forget: "✗ the then branch uses f, the else branch doesn't: both must use the same linear variables (no weakening)",
      finish: 'File ⊕ Unit ⊸ Unit',
    });
    expect(verdicts(src('lin-bang'))).toEqual({
      twice: '!(A ⊸ A) ⊸ A ⊸ A', copy: '!A ⊸ !A ⊗ !A', drop: '!A ⊸ Unit',
      promote: '✗ !x can be copied, so it may only use unrestricted variables, and x is linear',
    });
    expect(verdicts(src('lin-logic'))).toMatchObject({
      comm: 'A ⊗ B ⊸ B ⊗ A', pick: 'A & B ⊸ A', curry: '(A ⊗ B ⊸ C) ⊸ A ⊸ B ⊸ C', distrib: 'A ⊗ (B ⊕ C) ⊸ (A ⊗ B) ⊕ (A ⊗ C)',
    });
  });

  it('swap, step by step', () => {
    expect(lines(derivationOf(src('lin-first'), 'swap'))).toEqual([
      'T-Abs: · ⊢ λp:A ⊗ B. let (a, b) = p in (b, a) : A ⊗ B ⊸ B ⊗ A',
      '  T-LetPair: p : A ⊗ B ⊢ let (a, b) = p in (b, a) : B ⊗ A',
      '    T-Var: p : A ⊗ B ⊢ p : A ⊗ B',
      '    T-Pair: a : A, b : B ⊢ (b, a) : B ⊗ A',
      '      T-Var: b : B ⊢ b : B',
      '      T-Var: a : A ⊢ a : A',
    ]);
  });

  it('where the derivations put Weakening and Contraction', () => {
    const files = src('lin-files');
    // useAfterClose: the error is on T-LetUnit, whose two premises both use f
    const uac = derivationOf(files, 'useAfterClose');
    const letUnit = uac.premises[1];
    expect(letUnit.rule).toBe('T-LetUnit');
    expect(letUnit.error).toMatch(/^f is used in both/);
    expect(letUnit.premises.map((p) => printContext(p.gamma, p.delta))).toEqual(['f : File', 'f : File']);
    // affine: leak's body () gets a Weakening node
    expect(lines(derivationOf(files, 'leak', AFFINE)).slice(-2)).toEqual([
      '    Weakening [f unused]: f : File ⊢ () : Unit',
      '      T-Unit: · ⊢ () : Unit',
    ]);
    // unrestricted: doubleClose has a Contraction node that lists f twice above its bar
    const dc = lines(derivationOf(files, 'doubleClose', UNRESTRICTED));
    expect(dc[4]).toBe('  Contraction [f used twice]: f : File ⊢ let () = close f in close f : Unit');
    expect(dc[5]).toBe('    T-LetUnit: f : File, f : File ⊢ let () = close f in close f : Unit');
    // the first derivations: dup and kill in the STLC
    expect(rulesOf(derivationOf(src('lin-first'), 'dup', UNRESTRICTED))).toEqual(['T-Abs', 'Contraction', 'T-Pair', 'T-Var', 'T-Var']);
    expect(rulesOf(derivationOf(src('lin-first'), 'kill', UNRESTRICTED))).toEqual(['T-Abs', 'T-Abs', 'Weakening', 'T-Var']);
    // menu: both premises of T-With have c
    const menu = derivationOf(src('lin-with'), 'menu').premises[0];
    expect(menu.rule).toBe('T-With');
    expect(menu.premises.map((p) => printContext(p.gamma, p.delta))).toEqual(['c : Coin', 'c : Coin']);
    // forget, affine: a Weakening node on the else branch
    const forget = derivationOf(src('lin-plus'), 'forget', AFFINE).premises[0].premises[0];
    expect(forget.rule).toBe('T-If');
    expect(forget.premises[2].rule).toBe('Weakening');
    // twice: g is unrestricted, and its uses are T-UVar leaves with an empty Δ
    expect(lines(derivationOf(src('lin-bang'), 'twice')).slice(4)).toEqual([
      '      T-App: g : A ⊸ A ; x : A ⊢ g (g x) : A',
      '        T-UVar [g : A ⊸ A ∈ Γ]: g : A ⊸ A ; · ⊢ g : A ⊸ A',
      '        T-App: g : A ⊸ A ; x : A ⊢ g x : A',
      '          T-UVar [g : A ⊸ A ∈ Γ]: g : A ⊸ A ; · ⊢ g : A ⊸ A',
      '          T-Var: g : A ⊸ A ; x : A ⊢ x : A',
    ]);
  });

  it('branches share their context, and each must use its own variable', () => {
    expect(verdicts('let f = \\s : A + B. \\c : C. case s of inl a => (a, c) | inr b => (b, c)').f).toBe('✗ the branches have different types: A ⊗ C and B ⊗ C');
    expect(verdicts('let f = \\s : A + A. \\c : C. case s of inl a => (a, c) | inr b => (b, c)').f).toBe('A ⊕ A ⊸ C ⊸ A ⊗ C');
    expect(verdicts('let f = \\s : A + A. \\c : A. case s of inl a => c | inr b => b').f).toMatch(/^✗ a is never used in the inl branch/);
    expect(verdicts('let f = \\s : A + A. \\c : C. case s of inl a => (a, c) | inr b => (b, c)', AFFINE).f).toBe('A ⊕ A ⊸ C ⊸ A ⊗ C');
    // the scrutinee and the branches split the context
    expect(verdicts('let f = \\b : Bool. if b then b else b').f).toMatch(/^✗ b is used in both `b` and the branches/);
    expect(verdicts('let f = \\b : Bool. if b then b else b', RELEVANT).f).toBe('Bool ⊸ Bool');
  });

  it('the exercises', () => {
    const first = src('lin-first');
    const ex1 = (def: string) => acceptedBy(first + def);
    expect(ex1('let a = \\f : A -o A -o B. \\x : A. f x x')).toBe('relevant unrestricted');
    expect(ex1('let b = \\p : A * A. let (x, y) = p in (y, x)')).toBe('linear affine relevant unrestricted');
    expect(ex1('let c = \\p : A & B. (fst p, snd p)')).toBe('relevant unrestricted');
    expect(ex1('let d = \\p : A & B. <snd p, fst p>')).toBe('linear affine relevant unrestricted');
    expect(verdicts(first + 'let d = \\p : A & B. <snd p, fst p>').d).toBe('A & B ⊸ B & A');

    const files = src('lin-files');
    expect(verdicts(files + `let copyBoth = let f = open () in let g = open () in
  let f = write f in let g = write g in
  let () = close f in close g`).copyBoth).toBe('Unit');
    expect(verdicts(files + 'let closeIf = \\b : Bool. \\f : File. if b then close f else f').closeIf).toBe('✗ the branches have different types: Unit and File');
    expect(verdicts(files + 'let closeIf = \\b : Bool. \\f : File. if b then inr (close f) as File + Unit else inl f as File + Unit').closeIf).toBe('Bool ⊸ File ⊸ File ⊕ Unit');

    const logic = src('lin-logic');
    expect(verdicts(logic + `let cases = \\h : (A -o C) & (B -o C). \\s : A + B.
  case s of inl a => fst h a | inr b => snd h b`).cases).toBe('(A ⊸ C) & (B ⊸ C) ⊸ A ⊕ B ⊸ C');
    const cases2 = logic + `let cases2 = \\h : (A -o C) * (B -o C). \\s : A + B. let (f, g) = h in
  case s of inl a => f a | inr b => g b`;
    expect(verdicts(cases2).cases2).toMatch(/^✗ the inr branch uses g, the inl branch doesn't, and the inl branch uses f, the inr branch doesn't/);
    expect(acceptedBy(cases2)).toBe('affine unrestricted');
    expect(rulesOf(derivationOf(cases2, 'cases2', AFFINE)).filter((r) => r === 'Weakening')).toHaveLength(2);

    expect(acceptedBy('let t = \\x : A. \\y : B. x')).toBe('affine unrestricted');
    expect(acceptedBy('let t = \\x : A. (x, x)')).toBe('relevant unrestricted');
    expect(acceptedBy('let t = \\p : A * A. let (x, y) = p in x')).toBe('affine unrestricted');
    expect(acceptedBy('let t = \\x : A. \\y : B. (x, y)')).toBe('linear affine relevant unrestricted');

    expect(verdicts(src('lin-bang') + 'let k = \\x : !A. \\y : !B. let !a = x in let !b = y in a').k).toBe('!A ⊸ !B ⊸ A');
  });

  it('reports syntax errors with their line', () => {
    expect(() => checkLinearSource('let f = \\x. x')).toThrow(/needs the type of its variable/);
    expect(() => checkLinearSource('let f = inl x')).toThrow(/needs the sum type/);
    expect(verdicts('axiom c : A\nlet x : B = c').x).toBe('✗ its type is A, not B as declared');
    expect(verdicts('let x = (\\a : A. a, ()) \nlet (p, q) = x in p').main).toMatch(/^✗ q is never used/);
  });
});
