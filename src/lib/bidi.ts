// Bidirectional type checking (chapter 15).
//
// The checker has two modes, two functions that call each other:
//
//   synth Γ t       Γ ⊢ t ⇒ A    find the type of t (the type is an output)
//   check Γ t A     Γ ⊢ t ⇐ A    check t against a type known in advance (the type is an input)
//
// Pfenning's recipe decides which rule goes in which mode: the rules that take a value apart
// (application, fst, case, projection) synthesize, and the rules that build one (λ, pairs,
// injections, records) check. So a λ needs no annotation when it is checked against a function
// type: the type tells it the type of its parameter. A term that only synthesizes can still be
// checked, by the rule Sub⇐: synthesize its type and compare it with the one expected. And a
// term that only checks can still synthesize, if the program says its type: the ascription
// (t : A) (rule Anno⇒). That is all the annotations a program needs.
//
// The checker also elaborates: each derivation carries the fully annotated term of chapter 4
// (`elab`) that the program means, which the plain checker of typecheck.ts accepts.
//
// Gradual typing: the unknown type ? is consistent with every type (see consistency.ts). Where
// Sub⇐ meets two types that are consistent but not equal, the elaborated term gets a cast
// ⟨B ⇐ A⟩ t, which checks at run time what the checker could not check before.

import type { Program } from './parser';
import { foldAliases, itemDoc, layout, print, printType } from './print';
import { type Path, type Term, type Type, Bool, Nat, Unit, arrow, children, prod, replaceAt, subtermAt, typeEq, withChildren } from './syntax';
import type { Ctx, Derivation, Globals, ItemResult } from './typecheck';
import { DYN, consistent } from './consistency';

/** A cast inserted by elaboration: where it is (the source term) and what it checks. */
export interface CastInfo { label: string; from: Type; to: Type; term: Term }

export interface BidiOptions {
  /** Type abbreviations, folded back into the types of error messages. */
  aliases?: readonly { name: string; type: Type }[];
}

const clip = (s: string, n = 40) => s.length > n ? s.slice(0, n - 1) + '…' : s;

/** A checker for one program: its definitions' types, and the casts elaboration inserts (numbered ℓ1, ℓ2, …). */
function checker(globals: Globals, opts: BidiOptions, casts: CastInfo[]) {
  const show = (T: Type) => printType(opts.aliases ? foldAliases(T, opts.aliases) : T);
  const castTo = (e: Term, A: Type, B: Type, src: Term): Term => {
    if (typeEq(A, B)) return e;
    const label = `ℓ${casts.length + 1}`;
    casts.push({ label, from: A, to: B, term: src });
    return { tag: 'Cast', arg: e, from: A, to: B, label };
  };
  /** The arrow, product or sum a type must be: a ? stands for ?→?, ?×? or ?+?, through a cast. */
  const match = (T: Type, tag: 'Arrow' | 'Prod' | 'Sum'): { T: Type; dyn: boolean } => {
    if (T.tag !== 'Dyn') return { T, dyn: false };
    return { T: tag === 'Arrow' ? arrow(DYN, DYN) : { tag, left: DYN, right: DYN }, dyn: true };
  };

  const synth = (t: Term, ctx: Ctx, why = 'where nothing says what its type should be'): Derivation => {
    const ok = (rule: string, T: Type, premises: Derivation[], elab: Term, extra: Partial<Derivation> = {}): Derivation =>
      ({ rule, ctx, term: t, type: T, premises, mode: '⇒', elab, ...extra });
    const fail = (rule: string, error: string, premises: Derivation[] = []): Derivation => ({ rule, ctx, term: t, type: null, premises, mode: '⇒', error });
    const blocked = (rule: string, premises: Derivation[]): Derivation => ({ rule, ctx, term: t, type: null, premises, mode: '⇒' });
    const all = (ps: Derivation[]) => ps.every((p) => p.type);

    switch (t.tag) {
      case 'True': return ok('True⇒', Bool, [], t);
      case 'False': return ok('False⇒', Bool, [], t);
      case 'Zero': return ok('Zero⇒', Nat, [], t);
      case 'Unit': return ok('Unit⇒', Unit, [], t);
      case 'Var': {
        for (let i = ctx.length - 1; i >= 0; i--) {
          if (ctx[i][0] === t.name) return ok('Var⇒', ctx[i][1], [], t, { side: `${t.name}:${show(ctx[i][1])} ∈ Γ` });
        }
        if (globals.has(t.name)) {
          const T = globals.get(t.name);
          if (!T) return fail('Var⇒', `${t.name} has no type: its definition has an error`);
          return ok('Var⇒', T, [], t, { side: `${t.name}:${show(T)} is defined above` });
        }
        return fail('Var⇒', `${t.name} is not in the context`);
      }
      case 'Succ': case 'Pred': case 'IsZero': {
        const rule = t.tag === 'Succ' ? 'Succ⇒' : t.tag === 'Pred' ? 'Pred⇒' : 'IsZero⇒';
        const p = check(t.arg, ctx, Nat);
        if (!p.type) return blocked(rule, [p]);
        return ok(rule, t.tag === 'IsZero' ? Bool : Nat, [p], { tag: t.tag, arg: p.elab! });
      }
      case 'Lam': {
        if (!t.ann) {
          return fail('Abs⇒', `λ${t.param}. … has no annotation, so its type can't be synthesized, only checked against a known function type. ` +
            `It is ${why}: annotate the parameter (λ${t.param}:T. …), or ascribe the whole function ((λ${t.param}. … : T → U))`);
        }
        const p = synth(t.body, [...ctx, [t.param, t.ann]], 'the body of a λ whose result type is not known');
        if (!p.type) return blocked('Abs⇒', [p]);
        return ok('Abs⇒', arrow(t.ann, p.type), [p], { tag: 'Lam', param: t.param, ann: t.ann, body: p.elab! });
      }
      case 'App': {
        const f = synth(t.fn, ctx, 'the function of an application, whose type the checker must find first');
        if (!f.type) return blocked('App⇒', [f]);
        const { T: F, dyn } = match(f.type, 'Arrow');
        if (F.tag !== 'Arrow') return fail('App⇒', `this applies something of type ${show(f.type)}, which is not a function`, [f]);
        const a = check(t.arg, ctx, F.from);
        if (!a.type) return blocked('App⇒', [f, a]);
        const fe = dyn ? castTo(f.elab!, DYN, F, t.fn) : f.elab!;
        return ok('App⇒', F.to, [f, a], { tag: 'App', fn: fe, arg: a.elab! }, dyn ? { side: '? ▷ ? → ?' } : {});
      }
      case 'If': {
        // the first branch says the type; the second is checked against it
        const c = check(t.cond, ctx, Bool);
        const a = synth(t.then, ctx, 'the first branch of an if whose type is not known (it says the type, and the other branch is checked against it)');
        const ps = [c, a];
        if (a.type) ps.push(check(t.else, ctx, a.type));
        if (!all(ps) || ps.length < 3) return blocked('If⇒', ps);
        return ok('If⇒', a.type!, ps, { tag: 'If', cond: c.elab!, then: a.elab!, else: ps[2].elab! });
      }
      case 'Pair': {
        const ps = [synth(t.fst, ctx, 'in a pair whose type is not known'), synth(t.snd, ctx, 'in a pair whose type is not known')];
        if (!all(ps)) return blocked('Pair⇒', ps);
        return ok('Pair⇒', prod(ps[0].type!, ps[1].type!), ps, { tag: 'Pair', fst: ps[0].elab!, snd: ps[1].elab! });
      }
      case 'Fst': case 'Snd': {
        const rule = t.tag === 'Fst' ? 'Fst⇒' : 'Snd⇒';
        const p = synth(t.arg, ctx, `the argument of ${t.tag.toLowerCase()}`);
        if (!p.type) return blocked(rule, [p]);
        const { T: P, dyn } = match(p.type, 'Prod');
        if (P.tag !== 'Prod') return fail(rule, `${t.tag.toLowerCase()} needs a pair, but its argument has type ${show(p.type)}`, [p]);
        const e = dyn ? castTo(p.elab!, DYN, P, t.arg) : p.elab!;
        return ok(rule, t.tag === 'Fst' ? P.left : P.right, [p], { tag: t.tag, arg: e });
      }
      case 'Inl': case 'Inr': {
        const kw = t.tag.toLowerCase(), rule = t.tag === 'Inl' ? 'Inl⇒' : 'Inr⇒';
        if (!t.ann) {
          return fail(rule, `${kw} t has no annotation, so its type can't be synthesized, only checked against a known sum type. ` +
            `It is ${why}: write (${kw} t : T + U), or ${kw} t as T + U`);
        }
        const S = t.ann;
        if (S.tag !== 'Sum') return fail(rule, `${kw} … as T needs a sum type T₁ + T₂, but ${show(S)} is not one`);
        const p = check(t.arg, ctx, t.tag === 'Inl' ? S.left : S.right);
        if (!p.type) return blocked(rule, [p]);
        return ok(rule, S, [p], { tag: t.tag, arg: p.elab!, ann: S });
      }
      case 'Case': {
        const s = synth(t.scrut, ctx, 'the argument of case, whose type the checker must find first');
        if (!s.type) return blocked('Case⇒', [s]);
        const { T: S, dyn } = match(s.type, 'Sum');
        if (S.tag !== 'Sum') return fail('Case⇒', `case needs a value of a sum type, but this one has type ${show(s.type)}`, [s]);
        const l = synth(t.left, [...ctx, [t.lx, S.left]], 'the first branch of a case whose type is not known (it says the type, and the other branch is checked against it)');
        const ps = [s, l];
        if (l.type) ps.push(check(t.right, [...ctx, [t.rx, S.right]], l.type));
        if (!all(ps) || ps.length < 3) return blocked('Case⇒', ps);
        const se = dyn ? castTo(s.elab!, DYN, S, t.scrut) : s.elab!;
        return ok('Case⇒', l.type!, ps, { ...t, scrut: se, left: l.elab!, right: ps[2].elab! });
      }
      case 'Record': {
        const ps = t.fields.map((f) => synth(f.term, ctx, 'in a record whose type is not known'));
        if (!all(ps)) return blocked('Rcd⇒', ps);
        return ok('Rcd⇒', { tag: 'Record', fields: t.fields.map((f, i) => ({ label: f.label, type: ps[i].type! })) }, ps,
          { tag: 'Record', fields: t.fields.map((f, i) => ({ label: f.label, term: ps[i].elab! })) });
      }
      case 'Proj': {
        const p = synth(t.arg, ctx, 'the argument of a projection');
        if (!p.type) return blocked('Proj⇒', [p]);
        const R = p.type;
        if (R.tag === 'Dyn') return fail('Proj⇒', `this has type ?, so its fields are unknown: ascribe it a record type first, (t : {${t.label}: T}).${t.label}`, [p]);
        if (R.tag !== 'Record') return fail('Proj⇒', `.${t.label} needs a record, but this has type ${show(R)}`, [p]);
        const f = R.fields.find((f) => f.label === t.label);
        if (!f) return fail('Proj⇒', `the record type ${show(R)} has no field ${t.label}`, [p]);
        return ok('Proj⇒', f.type, [p], { ...t, arg: p.elab! });
      }
      case 'Let': {
        const v = synth(t.value, ctx, `the value of let ${t.name} = …, whose type becomes the type of ${t.name}`);
        if (!v.type) return blocked('Let⇒', [v]);
        const b = synth(t.body, [...ctx, [t.name, v.type]], why);
        if (!b.type) return blocked('Let⇒', [v, b]);
        return ok('Let⇒', b.type, [v, b], { ...t, value: v.elab!, body: b.elab! });
      }
      case 'Fix': {
        const p = synth(t.arg, ctx, 'the argument of fix, whose type is not known');
        if (!p.type) return blocked('Fix⇒', [p]);
        const { T: F, dyn } = match(p.type, 'Arrow');
        if (F.tag !== 'Arrow') return fail('Fix⇒', `fix needs a function, but its argument has type ${show(p.type)}`, [p]);
        if (!typeEq(F.from, F.to)) return fail('Fix⇒', `fix needs a function from a type to itself, T → T, but its argument has type ${show(p.type)}`, [p]);
        return ok('Fix⇒', F.to, [p], { tag: 'Fix', arg: dyn ? castTo(p.elab!, DYN, F, t.arg) : p.elab! });
      }
      case 'Ascribe': {
        // (t : A): the program says the type, so check t against it. The ascription is gone after elaboration.
        const p = check(t.arg, ctx, t.ann);
        if (!p.type) return blocked('Anno⇒', [p]);
        return ok('Anno⇒', t.ann, [p], p.elab!);
      }
      default:
        return fail('—', 'this construct is not part of this language');
    }
  };

  const check = (t: Term, ctx: Ctx, T: Type): Derivation => {
    const node = (rule: string, good: boolean, premises: Derivation[], elab?: Term, extra: Partial<Derivation> = {}): Derivation =>
      ({ rule, ctx, term: t, type: good ? T : null, goal: T, premises, mode: '⇐', ...(good && elab ? { elab } : {}), ...extra });
    const ok = (rule: string, premises: Derivation[], elab: Term, extra: Partial<Derivation> = {}) => node(rule, true, premises, elab, extra);
    const fail = (rule: string, error: string, premises: Derivation[] = []) => node(rule, false, premises, undefined, { error });
    const blocked = (rule: string, premises: Derivation[]) => node(rule, false, premises);
    const all = (ps: Derivation[]) => ps.every((p) => p.type);

    switch (t.tag) {
      case 'Lam': {
        if (t.ann) break; // an annotated λ synthesizes: Sub⇐ compares its type with T
        const { T: A, dyn } = match(T, 'Arrow');
        if (A.tag !== 'Arrow') return fail('Abs⇐', `λ${t.param}. … is a function, but it is checked against ${show(T)}, which is not a function type`);
        const p = check(t.body, [...ctx, [t.param, A.from]], A.to);
        if (!p.type) return blocked('Abs⇐', [p]);
        const e: Term = { tag: 'Lam', param: t.param, ann: A.from, body: p.elab! };
        return ok('Abs⇐', [p], dyn ? castTo(e, A, DYN, t) : e, dyn ? { side: '? ▷ ? → ?' } : {});
      }
      case 'If': {
        const ps = [check(t.cond, ctx, Bool), check(t.then, ctx, T), check(t.else, ctx, T)];
        if (!all(ps)) return blocked('If⇐', ps);
        return ok('If⇐', ps, { tag: 'If', cond: ps[0].elab!, then: ps[1].elab!, else: ps[2].elab! });
      }
      case 'Pair': {
        if (T.tag !== 'Prod') break;
        const ps = [check(t.fst, ctx, T.left), check(t.snd, ctx, T.right)];
        if (!all(ps)) return blocked('Pair⇐', ps);
        return ok('Pair⇐', ps, { tag: 'Pair', fst: ps[0].elab!, snd: ps[1].elab! });
      }
      case 'Inl': case 'Inr': {
        if (t.ann) break;
        const kw = t.tag.toLowerCase(), rule = t.tag === 'Inl' ? 'Inl⇐' : 'Inr⇐';
        if (T.tag === 'Dyn') return fail(rule, `${kw} t is checked against ?, which doesn't say which sum type it builds: write ${kw} t as T + U`);
        if (T.tag !== 'Sum') return fail(rule, `${kw} t builds a value of a sum type, but it is checked against ${show(T)}, which is not one`);
        const p = check(t.arg, ctx, t.tag === 'Inl' ? T.left : T.right);
        if (!p.type) return blocked(rule, [p]);
        return ok(rule, [p], { tag: t.tag, arg: p.elab!, ann: T });
      }
      case 'Case': {
        const s = synth(t.scrut, ctx, 'the argument of case, whose type the checker must find first');
        if (!s.type) return blocked('Case⇐', [s]);
        const { T: S, dyn } = match(s.type, 'Sum');
        if (S.tag !== 'Sum') return fail('Case⇐', `case needs a value of a sum type, but this one has type ${show(s.type)}`, [s]);
        const ps = [s, check(t.left, [...ctx, [t.lx, S.left]], T), check(t.right, [...ctx, [t.rx, S.right]], T)];
        if (!all(ps)) return blocked('Case⇐', ps);
        return ok('Case⇐', ps, { ...t, scrut: dyn ? castTo(s.elab!, DYN, S, t.scrut) : s.elab!, left: ps[1].elab!, right: ps[2].elab! });
      }
      case 'Record': {
        if (T.tag !== 'Record') break;
        const same = T.fields.length === t.fields.length && T.fields.every((f, i) => f.label === t.fields[i].label);
        if (!same) return fail('Rcd⇐', `this record has the fields ${t.fields.map((f) => f.label).join(', ') || 'none'}, but it is checked against ${show(T)}`);
        const ps = t.fields.map((f, i) => check(f.term, ctx, T.fields[i].type));
        if (!all(ps)) return blocked('Rcd⇐', ps);
        return ok('Rcd⇐', ps, { tag: 'Record', fields: t.fields.map((f, i) => ({ label: f.label, term: ps[i].elab! })) });
      }
      case 'Let': {
        const v = synth(t.value, ctx, `the value of let ${t.name} = …, whose type becomes the type of ${t.name}`);
        if (!v.type) return blocked('Let⇐', [v]);
        const b = check(t.body, [...ctx, [t.name, v.type]], T);
        if (!b.type) return blocked('Let⇐', [v, b]);
        return ok('Let⇐', [v, b], { ...t, value: v.elab!, body: b.elab! });
      }
      case 'Fix': {
        const p = check(t.arg, ctx, arrow(T, T));
        if (!p.type) return blocked('Fix⇐', [p]);
        return ok('Fix⇐', [p], { tag: 'Fix', arg: p.elab! });
      }
    }
    // Sub⇐: no rule checks this form, so synthesize its type and compare
    const p = synth(t, ctx);
    if (!p.type) return blocked('Sub⇐', [p]);
    const A = p.type;
    if (typeEq(A, T)) return ok('Sub⇐', [p], p.elab!, { side: `${show(A)} = ${show(T)}` });
    if (consistent(A, T)) return ok('Sub⇐', [p], castTo(p.elab!, A, T, t), { side: `${show(A)} ~ ${show(T)}: cast ${'ℓ' + casts.length}` });
    return fail('Sub⇐', `${clip(print(t))} has type ${show(A)}, but it is checked against ${show(T)}`, [p]);
  };

  return { synth, check };
}

export interface BidiResult {
  items: ItemResult[];
  /** The casts elaboration inserted (gradual typing). */
  casts: CastInfo[];
}

/** Check a program bidirectionally: a definition with a signature is checked against it; the others, and the result, synthesize. */
export function checkProgramBidi(prog: Program, opts: BidiOptions = {}): BidiResult {
  const globals = new Map<string, Type | null>();
  const casts: CastInfo[] = [];
  const { synth, check } = checker(globals, opts, casts);
  const items: ItemResult[] = [];
  for (const d of prog.defs) {
    const derivation = d.ann ? check(d.term, [], d.ann) : synth(d.term, [], `a definition without a signature (let ${d.name} : T = … would give it one)`);
    globals.set(d.name, derivation.type);
    items.push({ name: d.name, line: d.line, derivation, type: derivation.type });
  }
  if (prog.main) {
    const derivation = synth(prog.main.term, [], 'the result of the program, whose type nothing says (ascribe it: (t : T))');
    items.push({ name: null, line: prog.main.line, derivation, type: derivation.type });
  }
  return { items, casts };
}

/** The program elaborated: every λ and injection annotated, ascriptions and signatures gone, casts inserted. Null if it doesn't check. */
export function elaborate(prog: Program, items: ItemResult[]): Program | null {
  if (items.some((it) => !it.type || !it.derivation.elab)) return null;
  const n = prog.defs.length;
  return {
    defs: prog.defs.map((d, i) => ({ name: d.name, line: d.line, term: items[i].derivation.elab! })),
    types: prog.types,
    main: prog.main ? { line: prog.main.line, term: items[n].derivation.elab! } : null,
  };
}

/** Every cast in a term, outermost first. */
export function castsIn(t: Term, out: (Term & { tag: 'Cast' })[] = []): (Term & { tag: 'Cast' })[] {
  if (t.tag === 'Cast') out.push(t);
  for (const c of children(t)) castsIn(c, out);
  return out;
}

// ---------- which annotations does a program need? ----------

export type AnnKind = 'parameter' | 'injection' | 'ascription' | 'signature';

/** An annotation written in the program: on an item's signature (path null) or on the subterm at `path`. */
export interface AnnSite { item: number; path: Path | null; kind: AnnKind; type: Type; line: number }

const items = (p: Program) => [...p.defs.map((d) => ({ term: d.term, ann: d.ann, line: d.line })), ...(p.main ? [{ term: p.main.term, ann: undefined, line: p.main.line }] : [])];

export function annotationSites(prog: Program): AnnSite[] {
  const out: AnnSite[] = [];
  for (const [i, it] of items(prog).entries()) {
    if (it.ann) out.push({ item: i, path: null, kind: 'signature', type: it.ann, line: it.line });
    const walk = (t: Term, path: Path) => {
      if (t.tag === 'Lam' && t.ann) out.push({ item: i, path, kind: 'parameter', type: t.ann, line: it.line });
      if ((t.tag === 'Inl' || t.tag === 'Inr') && t.ann) out.push({ item: i, path, kind: 'injection', type: t.ann, line: it.line });
      if (t.tag === 'Ascribe') out.push({ item: i, path, kind: 'ascription', type: t.ann, line: it.line });
      children(t).forEach((c, k) => walk(c, [...path, k]));
    };
    walk(it.term, []);
  }
  return out;
}

/** How an annotation reads in the program, e.g. λx:Nat or inl … as Nat + Bool. */
export function siteText(prog: Program, s: AnnSite, show: (T: Type) => string = printType): string {
  const it = items(prog)[s.item];
  if (!s.path) return `${prog.defs[s.item]?.name ?? ''} : ${show(s.type)}`;
  const t = subtermAt(it.term, s.path);
  if (t.tag === 'Lam') return `λ${t.param}:${show(s.type)}`;
  if (t.tag === 'Inl' || t.tag === 'Inr') return `${t.tag.toLowerCase()} … as ${show(s.type)}`;
  return `(${clip(print((t as Term & { tag: 'Ascribe' }).arg), 24)} : ${show(s.type)})`;
}

/** The program without one annotation. */
export function withoutAnnotation(prog: Program, s: AnnSite): Program {
  const strip = (t: Term): Term => {
    const u = subtermAt(t, s.path!);
    const v: Term = u.tag === 'Ascribe' ? u.arg : u.tag === 'Lam' || u.tag === 'Inl' || u.tag === 'Inr' ? { ...u, ann: null } : u;
    return replaceAt(t, s.path!, v);
  };
  const n = prog.defs.length;
  return {
    ...prog,
    defs: prog.defs.map((d, i) => i !== s.item ? d : s.path ? { ...d, term: strip(d.term) } : { name: d.name, term: d.term, line: d.line }),
    main: prog.main && s.item === n && s.path ? { ...prog.main, term: strip(prog.main.term) } : prog.main,
  };
}

/** Does `q` check, with the same types as `p` (whose items are `ref`)? */
function sameTypes(q: Program, ref: BidiResult, opts: BidiOptions): { ok: boolean; error?: string } {
  const { items: r, casts } = checkProgramBidi(q, opts);
  const bad = r.find((it) => !it.type);
  if (bad) {
    let e: Derivation | null = null;
    const first = (d: Derivation): Derivation | null => { for (const p of d.premises) { const x = first(p); if (x) return x; } return d.error ? d : null; };
    e = first(bad.derivation);
    return { ok: false, error: e?.error ?? 'type error' };
  }
  const i = r.findIndex((it, k) => !typeEq(it.type!, ref.items[k].type!));
  if (i >= 0) return { ok: false, error: `${r[i].name ?? 'the result'} now has type ${printType(r[i].type!)} instead of ${printType(ref.items[i].type!)}` };
  // gradual typing: a parameter that loses its annotation may get the type ?, which means more checks at run time
  if (casts.length > ref.casts.length) return { ok: false, error: `the program needs more casts: ${casts.length} instead of ${ref.casts.length}` };
  return { ok: true };
}

export interface AnnVerdict { site: AnnSite; needed: boolean; error?: string }

/** For each annotation: does the program still check, with the same types, without it (and with all the others)? */
export function annotationVerdicts(prog: Program, opts: BidiOptions = {}): AnnVerdict[] | null {
  const ref = checkProgramBidi(prog, opts);
  if (ref.items.some((it) => !it.type)) return null;
  return annotationSites(prog).map((site) => {
    const r = sameTypes(withoutAnnotation(prog, site), ref, opts);
    return { site, needed: !r.ok, ...(r.error ? { error: r.error } : {}) };
  });
}

/**
 * Remove annotations one at a time, in reading order, keeping each removal after which the
 * program still checks with the same types. The result needs every annotation it has left.
 */
export function minimize(prog: Program, opts: BidiOptions = {}): { program: Program; removed: number } | null {
  const ref = checkProgramBidi(prog, opts);
  if (ref.items.some((it) => !it.type)) return null;
  let cur = prog, removed = 0;
  for (let i = 0; ; ) {
    const sites = annotationSites(cur);
    if (i >= sites.length) break;
    const q = withoutAnnotation(cur, sites[i]);
    if (sameTypes(q, ref, opts).ok) { cur = q; removed++; } else i++;
  }
  return { program: cur, removed };
}

// ---------- printing a program back ----------

/** Apply f to every type written in t. */
export function mapTypes(t: Term, f: (T: Type) => Type): Term {
  const u = withChildren(t, children(t).map((c) => mapTypes(c, f)));
  switch (u.tag) {
    case 'Lam': case 'Inl': case 'Inr': return u.ann ? { ...u, ann: f(u.ann) } : u;
    case 'Ascribe': return { ...u, ann: f(u.ann) };
    case 'Cast': return { ...u, from: f(u.from), to: f(u.to) };
    default: return u;
  }
}

/** The program as source text. With `ascii`, it parses back at the bidi level. */
export function printProgram(prog: Program, opts: { ascii?: boolean; width?: number } = {}): string {
  const lines: string[] = [];
  const aliases: { name: string; type: Type }[] = [];
  const fold = (T: Type) => foldAliases(T, aliases);
  for (const ty of prog.types ?? []) {
    lines.push(`type ${ty.name} = ${printType(fold(ty.type), opts.ascii)}`);
    aliases.push(ty);
  }
  const item = (head: string, t: Term) => layout(itemDoc(head, mapTypes(t, fold), { ascii: opts.ascii }), opts.width);
  for (const d of prog.defs) lines.push(item(`let ${d.name}${d.ann ? ` : ${printType(fold(d.ann), opts.ascii)}` : ''} = `, d.term));
  if (prog.main) lines.push(item('', prog.main.term));
  // with a width, a blank line between definitions that take several lines
  return lines.join(opts.width && lines.some((l) => l.includes('\n')) ? '\n\n' : '\n');
}
