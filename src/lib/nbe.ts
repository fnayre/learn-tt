// How a dependent type checker decides that two types are equal (chapter 19).
//
// Two ways, which agree:
//
// 1. `convert`, on terms: compute both sides to weak head normal form, compare their outermost
//    constructors, and compare what is under them the same way, recursively. Under a binder, both
//    sides get the same fresh variable. A variable has no definition, so an elimination applied to
//    it (an application, fst, if, natrec…) can't compute: the term is *neutral*, and two neutral
//    terms are equal when they have the same variable at their head and equal eliminations. η
//    compares a λ with a term that is not one by applying both to a fresh variable, and a pair with a
//    term that is not one by comparing their projections. The result is a derivation of A ≡ B (or of
//    A ≢ B), which the Lab shows; the checker of chapters 16 to 19 decides T-Conv with it.
//
// 2. Normalization by evaluation: `evaluate` turns a term into a value, with closures for the
//    binders, and a neutral value for an elimination stuck on a variable; `readBack` turns a value
//    back into a term, in normal form, by applying closures to fresh variables. `nbeNormalize` is
//    the two in a row, and `valuesEqual` compares two values directly, with η. Values are always in
//    weak head normal form, so this is the first algorithm with whnf for free.

import { type BaseName, type ConstInfo, type DTerm, type Defs, NormalizeError, alphaEq, children, dapp, freeVars, fresh, numeralValue, printD, subst, whnf } from './pi';
import { constArity, constName, iota, mkConst, spineOf } from './inductive';

// ---------- the conversion algorithm, on terms ----------

/** A derivation of A ≡ B (ok) or of A ≢ B, as the algorithm found it. */
export interface EqNode {
  left: DTerm;
  right: DTerm;
  ok: boolean;
  /** ≡-Refl, ≡-Whnf, ≡-Var, ≡-App, ≡-Lam, ≡-Pi, ≡-η, ≡-η×, … or ≢ where the heads differ. */
  rule: string;
  premises: EqNode[];
  /** Shown next to the rule: the fresh variable of a binder, why the heads differ… */
  side?: string;
}

const RULE_NAMES: Partial<Record<DTerm['tag'], string>> = {
  Pi: '≡-Pi', Sigma: '≡-Σ', Lam: '≡-Lam', App: '≡-App', Pair: '≡-Pair', Fst: '≡-Fst', Snd: '≡-Snd',
  Succ: '≡-Succ', If: '≡-If', NatRec: '≡-NatRec', Absurd: '≡-Absurd',
};

/** What the outermost constructor of a term in weak head normal form is, in words. */
export function headOf(t: DTerm): string {
  switch (t.tag) {
    case 'Var': return `the variable ${t.name}`;
    case 'Sort': case 'Base': return t.tag === 'Sort' ? (t.level ? `Type${t.level}` : t.sort) : t.name;
    case 'Pi': return 'a Π type';
    case 'Sigma': return 'a Σ type';
    case 'Lam': return 'a λ';
    case 'Pair': return 'a pair';
    case 'Zero': return '0';
    case 'Succ': { const n = numeralValue(t); return n !== null ? String(n) : 'succ'; }
    case 'True': return 'true';
    case 'False': return 'false';
    case 'UnitV': return 'unit';
    case 'Const': return describeConst(t.info);
    default: {
      // a type or a constructor applied to arguments (chapter 20)
      const sp = spineOf(t);
      if (sp.head.tag === 'Const' && !(sp.head.info.kind === 'elim' && sp.args.length >= constArity(sp.head.info))) return describeConst(sp.head.info);
      // a neutral term: an elimination stuck on a variable
      const h = neutralHead(t);
      return h ? `stuck on ${h}` : printD(t);
    }
  }
}

const describeConst = (c: ConstInfo) => c.kind === 'con' ? `the constructor ${constName(c)}` : constName(c);

/** The variable a neutral term is stuck on, or null if the term is not neutral. */
export function neutralHead(t: DTerm): string | null {
  for (;;) {
    switch (t.tag) {
      case 'Var': return t.name;
      case 'App': {
        // an eliminator waits for its target; a type or a constructor applied to arguments is not neutral
        const sp = spineOf(t);
        if (sp.head.tag === 'Const') {
          const a = constArity(sp.head.info);
          if (sp.head.info.kind !== 'elim' || sp.args.length < a) return null;
          t = sp.args[a - 1];
          continue;
        }
        t = sp.head;
        continue;
      }
      case 'Fst': case 'Snd': case 'Absurd': t = t.arg; continue;
      case 'If': t = t.cond; continue;
      case 'NatRec': t = t.scrut; continue;
      case 'Ann': t = t.term; continue;
      default: return null;
    }
  }
}

const FUEL = 200_000;

/** The names an algorithm must avoid when it makes up a fresh variable: the definitions, and every free variable around. */
function scopeOf(defs: Defs, ...ts: DTerm[]): Set<string> {
  const s = new Set<string>(defs.keys());
  for (const d of defs.values()) freeVars(d, s);
  for (const t of ts) freeVars(t, s);
  return s;
}

/**
 * Decide A ≡ B, definitional equality, and say how: a derivation whose leaves are syntactic
 * equalities (≡-Refl) or, when the answer is no, the first pair of different heads (≢). Throws a
 * NormalizeError if computing takes too long.
 */
export function convert(a: DTerm, b: DTerm, defs: Defs): EqNode {
  const scope = scopeOf(defs, a, b);
  const fuel = { n: FUEL };
  const freshVar = (base: string): DTerm => {
    const x = fresh(base, scope);
    scope.add(x);
    return { tag: 'Var', name: x };
  };

  const conv = (a: DTerm, b: DTerm): EqNode => {
    // 1. the same term, up to the names of bound variables: nothing to compute
    if (alphaEq(a, b)) return { left: a, right: b, ok: true, rule: '≡-Refl', premises: [] };
    // 2. compute both sides until their outermost constructor is visible
    const wa = whnf(a, defs, new Set(), fuel), wb = whnf(b, defs, new Set(), fuel);
    if (!alphaEq(wa, a) || !alphaEq(wb, b)) {
      const p = conv(wa, wb);
      return { left: a, right: b, ok: p.ok, rule: '≡-Whnf', premises: [p] };
    }
    // 3. compare the heads, and what is under them
    return heads(a, b);
  };

  const node = (a: DTerm, b: DTerm, rule: string, premises: EqNode[], side?: string): EqNode =>
    ({ left: a, right: b, ok: premises.every((p) => p.ok), rule, premises, ...(side ? { side } : {}) });

  /** Compare premises in order, stopping at the first that fails. */
  const all = (pairs: (() => EqNode)[]): EqNode[] => {
    const out: EqNode[] = [];
    for (const f of pairs) {
      const p = f();
      out.push(p);
      if (!p.ok) break;
    }
    return out;
  };

  const heads = (a: DTerm, b: DTerm): EqNode => {
    // η for functions: a λ is equal to f when its body is equal to f x, for a fresh x
    if (a.tag === 'Lam' && b.tag !== 'Lam' || b.tag === 'Lam' && a.tag !== 'Lam') {
      const lam = (a.tag === 'Lam' ? a : b) as Extract<DTerm, { tag: 'Lam' }>;
      if (!isConstructor(a.tag === 'Lam' ? b : a)) {
        const x = freshVar(lam.name);
        const body = (t: DTerm): DTerm => t.tag === 'Lam' ? subst(t.body, t.name, x) : { tag: 'App', fn: t, arg: x };
        return node(a, b, '≡-η', [conv(body(a), body(b))], `fresh ${printD(x)}`);
      }
    }
    // η for pairs: a pair is equal to p when its components are equal to fst p and snd p
    if (a.tag === 'Pair' && b.tag !== 'Pair' || b.tag === 'Pair' && a.tag !== 'Pair') {
      if (!isConstructor(a.tag === 'Pair' ? b : a)) {
        const proj = (t: DTerm, which: 'fst' | 'snd'): DTerm => t.tag === 'Pair' ? t[which] : { tag: which === 'fst' ? 'Fst' : 'Snd', arg: t };
        return node(a, b, '≡-η×', all([() => conv(proj(a, 'fst'), proj(b, 'fst')), () => conv(proj(a, 'snd'), proj(b, 'snd'))]));
      }
    }
    if (a.tag !== b.tag || a.tag === 'Var' || a.tag === 'Sort' || a.tag === 'Base' || a.tag === 'Const') {
      // alphaEq already said yes to equal variables, sorts and base types
      return { left: a, right: b, ok: false, rule: '≢', premises: [], side: `${headOf(a)} ≠ ${headOf(b)}` };
    }
    const ka = children(a).filter((c) => c.key !== 'ann'), kb = children(b).filter((c) => c.key !== 'ann');
    const made: string[] = [];
    const premises = all(ka.map((c, i) => () => {
      if (!c.binds.length) return conv(c.term, kb[i].term);
      // a binder whose variable is used on neither side, as in Nat → Nat: nothing to rename
      if (c.binds.every((n, j) => !freeVars(c.term).has(n) && !freeVars(kb[i].term).has(kb[i].binds[j]))) return conv(c.term, kb[i].term);
      // under a binder: the same fresh variable on both sides
      const xs = c.binds.map((n) => freshVar(n));
      made.push(...xs.map((x) => printD(x)));
      let l = c.term, r = kb[i].term;
      c.binds.forEach((n, j) => { l = subst(l, n, xs[j]); r = subst(r, kb[i].binds[j], xs[j]); });
      return conv(l, r);
    }));
    return node(a, b, RULE_NAMES[a.tag] ?? `≡-${a.tag}`, premises, made.length ? `fresh ${made.join(', ')}` : undefined);
  };

  return conv(a, b);
}

/**
 * Is this term in weak head normal form a constructor (a value), rather than neutral? A data type or
 * a constructor applied to all its arguments is one; applied to fewer, it is a function, as is an
 * eliminator waiting for arguments, and η applies to it.
 */
const isConstructor = (t: DTerm) => {
  if (['Sort', 'Base', 'Pi', 'Sigma', 'Lam', 'Pair', 'Zero', 'Succ', 'True', 'False', 'UnitV'].includes(t.tag)) return true;
  const sp = spineOf(t);
  return sp.head.tag === 'Const' && sp.head.info.kind !== 'elim' && sp.args.length === constArity(sp.head.info);
};

/** All the nodes of an equality derivation. */
export function eqNodes(n: EqNode, out: EqNode[] = []): EqNode[] {
  out.push(n);
  n.premises.forEach((p) => eqNodes(p, out));
  return out;
}

// ---------- normalization by evaluation ----------

/** What a variable stands for while evaluating. */
export type Env = ReadonlyMap<string, Value>;

/** A term whose free variables are given by an environment: the body of a binder, not yet run. */
export interface Closure { env: Env; names: string[]; body: DTerm }

/** What can be done to a neutral value, and is waiting for its variable to be known. */
export type Elim =
  | { tag: 'EApp'; arg: Value }
  | { tag: 'EFst' }
  | { tag: 'ESnd' }
  | { tag: 'EIf'; then: Value; else: Value }
  | { tag: 'ENatRec'; zero: Value; succ: Closure }
  | { tag: 'EAbsurd' }
  /** An eliminator (chapter 20), with its arguments before the target. */
  | { tag: 'EElim'; info: ConstInfo; args: Value[] };

export type Value =
  | { tag: 'VSort'; sort: 'Type' | 'Kind'; level?: number }
  | { tag: 'VBase'; name: BaseName }
  | { tag: 'VPi' | 'VSigma'; name: string; dom: Value; cod: Closure }
  | { tag: 'VLam'; name: string; body: Closure }
  | { tag: 'VPair'; fst: Value; snd: Value }
  | { tag: 'VZero' }
  | { tag: 'VSucc'; arg: Value }
  | { tag: 'VTrue' }
  | { tag: 'VFalse' }
  | { tag: 'VUnit' }
  /** A data type or a constructor (chapter 20), applied to some of its arguments. */
  | { tag: 'VCon'; info: ConstInfo; args: Value[] }
  /** An eliminator, applied to fewer arguments than it needs to compute. */
  | { tag: 'VElim'; info: ConstInfo; args: Value[] }
  /** A variable, with the eliminations applied to it, innermost first: x a b is x with [a, b]. */
  | { tag: 'VNeutral'; head: string; spine: Elim[] };

export const vvar = (name: string): Value => ({ tag: 'VNeutral', head: name, spine: [] });

/** An evaluator for one set of definitions: δ unfolds a definition by evaluating it, once. */
export class Evaluator {
  private globals = new Map<string, Value>();
  private fuel = { n: FUEL };
  /** How many steps it took: δ, β, and the rules of fst, snd, if and natrec. */
  steps = 0;

  constructor(readonly defs: Defs) {}

  private tick() {
    this.steps++;
    if (--this.fuel.n < 0) throw new NormalizeError('gave up computing: the term is too large');
  }

  private depth = 0;

  /** Run a term, in an environment that gives its variables values. */
  eval(t: DTerm, env: Env = new Map()): Value {
    // a program that never stops (possible only with unsafe data) must not overflow the stack
    if (++this.depth > 1000) { this.depth = 0; throw new NormalizeError('gave up computing: the computation goes too deep (does it ever stop?)'); }
    try { return this.eval1(t, env); } finally { if (this.depth > 0) this.depth--; }
  }

  private eval1(t: DTerm, env: Env): Value {
    switch (t.tag) {
      case 'Var': {
        const v = env.get(t.name);
        if (v) return v;
        const d = this.defs.get(t.name);
        if (!d) return vvar(t.name); // a variable bound outside, or a postulate: unknown
        let g = this.globals.get(t.name);
        if (!g) { this.tick(); g = this.eval(d); this.globals.set(t.name, g); }
        return g;
      }
      case 'Sort': return t.level ? { tag: 'VSort', sort: t.sort, level: t.level } : { tag: 'VSort', sort: t.sort };
      case 'Hole': throw new NormalizeError('a hole has no value: fill it in first');
      case 'Base': return { tag: 'VBase', name: t.name };
      case 'Pi': case 'Sigma':
        return { tag: t.tag === 'Pi' ? 'VPi' : 'VSigma', name: t.name, dom: this.eval(t.dom, env), cod: { env, names: [t.name], body: t.cod } };
      case 'Lam': return { tag: 'VLam', name: t.name, body: { env, names: [t.name], body: t.body } };
      case 'App': return this.apply(this.eval(t.fn, env), this.eval(t.arg, env));
      case 'Pair': return { tag: 'VPair', fst: this.eval(t.fst, env), snd: this.eval(t.snd, env) };
      case 'Fst': return this.fst(this.eval(t.arg, env));
      case 'Snd': return this.snd(this.eval(t.arg, env));
      case 'Zero': return { tag: 'VZero' };
      case 'Succ': return { tag: 'VSucc', arg: this.eval(t.arg, env) };
      case 'True': return { tag: 'VTrue' };
      case 'False': return { tag: 'VFalse' };
      case 'UnitV': return { tag: 'VUnit' };
      case 'If': {
        const c = this.eval(t.cond, env);
        if (c.tag === 'VTrue') { this.tick(); return this.eval(t.then, env); }
        if (c.tag === 'VFalse') { this.tick(); return this.eval(t.else, env); }
        return this.stuck(c, { tag: 'EIf', then: this.eval(t.then, env), else: this.eval(t.else, env) }, 'if');
      }
      case 'NatRec':
        return this.natrec(this.eval(t.scrut, env), this.eval(t.zero, env), { env, names: [t.k, t.r], body: t.succ });
      case 'Absurd': return this.stuck(this.eval(t.arg, env), { tag: 'EAbsurd' }, 'absurd');
      case 'Ann': return this.eval(t.term, env);
      case 'Const': return { tag: t.info.kind === 'elim' ? 'VElim' : 'VCon', info: t.info, args: [] };
    }
  }

  /** An eliminator with all its arguments: ι if the target is a constructor, and waiting if it is neutral. */
  elim(info: ConstInfo, args: Value[], target: Value): Value {
    const data = info.data;
    if (target.tag === 'VCon' && target.info.kind === 'con' && target.info.data.name === data.name && target.args.length === constArity(target.info)) {
      this.tick();
      // build the reduct as a term over placeholders, and run it with the placeholders bound to the values
      const env = new Map<string, Value>();
      const hole = (v: Value): DTerm => { const x = `%${env.size}`; env.set(x, v); return { tag: 'Var', name: x }; };
      const np = data.params.length, nc = data.cons.length;
      const ps = args.slice(0, np).map(hole), P = hole(args[np]), ms = args.slice(np + 1, np + 1 + nc).map(hole);
      const fields = target.args.slice(np).map(hole);
      return this.eval(iota(data, target.info.con!, ps, P, ms, fields), env);
    }
    return this.stuck(target, { tag: 'EElim', info, args }, constName(info));
  }

  /** Run the body of a binder, with values for the variables it binds. */
  instantiate(c: Closure, ...args: Value[]): Value {
    const env = new Map(c.env);
    c.names.forEach((n, i) => env.set(n, args[i]));
    return this.eval(c.body, env);
  }

  apply(f: Value, a: Value): Value {
    if (f.tag === 'VLam') { this.tick(); return this.instantiate(f.body, a); }
    if (f.tag === 'VCon') {
      if (f.args.length >= constArity(f.info)) throw new NormalizeError(`stuck: ${constName(f.info)} applied to too many arguments, which is ill typed`);
      return { ...f, args: [...f.args, a] };
    }
    if (f.tag === 'VElim') {
      const args = [...f.args, a];
      return args.length < constArity(f.info) ? { ...f, args } : this.elim(f.info, f.args, a);
    }
    return this.stuck(f, { tag: 'EApp', arg: a }, 'application');
  }

  fst(p: Value): Value {
    if (p.tag === 'VPair') { this.tick(); return p.fst; }
    return this.stuck(p, { tag: 'EFst' }, 'fst');
  }

  snd(p: Value): Value {
    if (p.tag === 'VPair') { this.tick(); return p.snd; }
    return this.stuck(p, { tag: 'ESnd' }, 'snd');
  }

  natrec(n: Value, zero: Value, succ: Closure): Value {
    // a loop rather than recursion on the number: natrec 1000 of … needs no deep stack
    const preds: Value[] = [];
    while (n.tag === 'VSucc') { preds.push(n.arg); n = n.arg; }
    let r = n.tag === 'VZero' ? zero : this.stuck(n, { tag: 'ENatRec', zero, succ }, 'natrec');
    if (n.tag === 'VZero') this.tick();
    for (let i = preds.length - 1; i >= 0; i--) { this.tick(); r = this.instantiate(succ, preds[i], r); }
    return r;
  }

  /** An elimination that can't compute: on a neutral value, it waits; on anything else, the term was ill typed. */
  private stuck(v: Value, e: Elim, what: string): Value {
    if (v.tag === 'VNeutral') return { tag: 'VNeutral', head: v.head, spine: [...v.spine, e] };
    throw new NormalizeError(`stuck: ${what} of ${v.tag.slice(1).toLowerCase()}, which is ill typed`);
  }
}

/** Turn a value back into a term, in normal form. `scope`: the names a fresh variable must avoid. */
export function readBack(ev: Evaluator, v: Value, scope: Set<string>): DTerm {
  const under = (c: Closure, names: string[], f: (body: DTerm, xs: string[]) => DTerm): DTerm => {
    const xs = names.map((n) => { const x = fresh(n, scope); scope.add(x); return x; });
    const body = readBack(ev, ev.instantiate(c, ...xs.map(vvar)), scope);
    xs.forEach((x) => scope.delete(x));
    return f(body, xs);
  };
  switch (v.tag) {
    case 'VSort': return v.level ? { tag: 'Sort', sort: v.sort, level: v.level } : { tag: 'Sort', sort: v.sort };
    case 'VBase': return { tag: 'Base', name: v.name };
    case 'VPi': case 'VSigma': {
      const dom = readBack(ev, v.dom, scope);
      return under(v.cod, [v.name], (cod, [x]) => ({ tag: v.tag === 'VPi' ? 'Pi' : 'Sigma', name: x, dom, cod }));
    }
    case 'VLam': return under(v.body, [v.name], (body, [x]) => ({ tag: 'Lam', name: x, ann: null, body }));
    case 'VPair': return { tag: 'Pair', fst: readBack(ev, v.fst, scope), snd: readBack(ev, v.snd, scope) };
    case 'VZero': return { tag: 'Zero' };
    case 'VSucc': return { tag: 'Succ', arg: readBack(ev, v.arg, scope) };
    case 'VTrue': return { tag: 'True' };
    case 'VFalse': return { tag: 'False' };
    case 'VUnit': return { tag: 'UnitV' };
    case 'VCon': case 'VElim': return dapp(mkConst(v.info), ...v.args.map((a) => readBack(ev, a, scope)));
    case 'VNeutral': {
      let t: DTerm = { tag: 'Var', name: v.head };
      for (const e of v.spine) {
        switch (e.tag) {
          case 'EApp': t = { tag: 'App', fn: t, arg: readBack(ev, e.arg, scope) }; break;
          case 'EFst': t = { tag: 'Fst', arg: t }; break;
          case 'ESnd': t = { tag: 'Snd', arg: t }; break;
          case 'EIf': t = { tag: 'If', cond: t, then: readBack(ev, e.then, scope), else: readBack(ev, e.else, scope) }; break;
          case 'ENatRec': {
            const scrut = t, zero = readBack(ev, e.zero, scope);
            t = under(e.succ, e.succ.names, (succ, [k, r]) => ({ tag: 'NatRec', scrut, zero, k, r, succ }));
            break;
          }
          case 'EAbsurd': t = { tag: 'Absurd', arg: t }; break;
          case 'EElim': t = { tag: 'App', fn: dapp(mkConst(e.info), ...e.args.map((a) => readBack(ev, a, scope))), arg: t }; break;
        }
      }
      return t;
    }
  }
}

/** Normalization by evaluation: run the term, then read the value back. */
export function nbeNormalize(t: DTerm, defs: Defs): DTerm {
  const ev = new Evaluator(defs);
  return readBack(ev, ev.eval(t), scopeOf(defs, t));
}

/** Are two values equal? The algorithm of `convert`, on values: no whnf needed, values are already in it. */
export function valuesEqual(ev: Evaluator, a: Value, b: Value, scope: Set<string>): boolean {
  const freshVar = (n: string) => { const x = fresh(n, scope); scope.add(x); return vvar(x); };
  const eq = (a: Value, b: Value): boolean => {
    // η: compare a function with anything by applying both to a fresh variable
    if (isFunction(a) || isFunction(b)) {
      const x = freshVar(a.tag === 'VLam' ? a.name : b.tag === 'VLam' ? b.name : 'x');
      return eq(ev.apply(a, x), ev.apply(b, x));
    }
    // η for pairs: compare the projections
    if ((a.tag === 'VPair' || b.tag === 'VPair') && (a.tag === 'VNeutral' || b.tag === 'VNeutral')) {
      return eq(ev.fst(a), ev.fst(b)) && eq(ev.snd(a), ev.snd(b));
    }
    switch (a.tag) {
      case 'VSort': return b.tag === 'VSort' && a.sort === b.sort && (a.level ?? 0) === (b.level ?? 0);
      case 'VBase': return b.tag === 'VBase' && a.name === b.name;
      case 'VZero': case 'VTrue': case 'VFalse': case 'VUnit': return a.tag === b.tag;
      case 'VSucc': return b.tag === 'VSucc' && eq(a.arg, b.arg);
      case 'VCon': return b.tag === 'VCon' && constName(a.info) === constName(b.info) && a.args.length === b.args.length && a.args.every((x, i) => eq(x, b.args[i]));
      case 'VPair': return b.tag === 'VPair' && eq(a.fst, b.fst) && eq(a.snd, b.snd);
      case 'VPi': case 'VSigma': {
        if (b.tag !== a.tag) return false;
        const b2 = b as typeof a;
        if (!eq(a.dom, b2.dom)) return false;
        const x = freshVar(a.name);
        return eq(ev.instantiate(a.cod, x), ev.instantiate(b2.cod, x));
      }
      case 'VNeutral': {
        // the same variable, with the same eliminations, applied to equal arguments
        if (b.tag !== 'VNeutral' || a.head !== b.head || a.spine.length !== b.spine.length) return false;
        return a.spine.every((e, i) => {
          const f = b.spine[i];
          if (e.tag !== f.tag) return false;
          switch (e.tag) {
            case 'EApp': return eq(e.arg, (f as typeof e).arg);
            case 'EIf': return eq(e.then, (f as typeof e).then) && eq(e.else, (f as typeof e).else);
            case 'EElim': {
              const g = f as typeof e;
              return constName(e.info) === constName(g.info) && e.args.every((x, i) => eq(x, g.args[i]));
            }
            case 'ENatRec': {
              const g = f as typeof e;
              if (!eq(e.zero, g.zero)) return false;
              const k = freshVar(e.succ.names[0]), r = freshVar(e.succ.names[1]);
              return eq(ev.instantiate(e.succ, k, r), ev.instantiate(g.succ, k, r));
            }
            default: return true;
          }
        });
      }
      default: return false;
    }
  };
  return eq(a, b);
}

/** A value that is a function: a closure, or a constructor or eliminator waiting for arguments. */
const isFunction = (v: Value) => v.tag === 'VLam' || v.tag === 'VElim' || (v.tag === 'VCon' && v.args.length < constArity(v.info));

/** A ≡ B, by normalization by evaluation: evaluate both, and compare the values. */
export function nbeEqual(a: DTerm, b: DTerm, defs: Defs): boolean {
  const ev = new Evaluator(defs);
  return valuesEqual(ev, ev.eval(a), ev.eval(b), scopeOf(defs, a, b));
}

// ---------- showing values ----------

/**
 * A value as text. Closures show their body as written, followed by the values of the variables
 * it uses from its environment: λx. plus x n [n ↦ 3]. Definitions are not listed.
 */
export function printValue(v: Value): string {
  return pv(v, 0);
}

function pv(v: Value, prec: number): string {
  const paren = (s: string, p: number) => prec > p ? `(${s})` : s;
  const clo = (c: Closure) => {
    const used = [...freeVars(c.body)].filter((x) => !c.names.includes(x) && c.env.has(x));
    const body = printD(c.body);
    return used.length ? `${body} [${used.map((x) => `${x} ↦ ${pv(c.env.get(x)!, 0)}`).join(', ')}]` : body;
  };
  switch (v.tag) {
    case 'VSort': return v.level ? `Type${v.level}` : v.sort;
    case 'VBase': return v.name;
    case 'VZero': return '0';
    case 'VTrue': return 'true';
    case 'VFalse': return 'false';
    case 'VUnit': return 'unit';
    case 'VSucc': {
      let n = 0, u: Value = v;
      while (u.tag === 'VSucc') { u = u.arg; n++; }
      if (u.tag === 'VZero') return String(n);
      return paren(`succ ${pv(v.arg, 4)}`, 3);
    }
    case 'VPair': return `(${pv(v.fst, 0)}, ${pv(v.snd, 0)})`;
    case 'VCon': case 'VElim': return v.args.length ? paren([constName(v.info), ...v.args.map((a) => pv(a, 4))].join(' '), 3) : constName(v.info);
    case 'VLam': return paren(`⟨λ${v.name}. ${clo(v.body)}⟩`, 4);
    case 'VPi': case 'VSigma': {
      const op = v.tag === 'VPi' ? '→' : '×';
      const c = v.cod;
      if (!freeVars(c.body).has(v.name)) {
        // not dependent: Nat × V. A body that is just a variable of the environment is shown as its value.
        const body = c.body.tag === 'Var' && c.env.has(c.body.name) ? pv(c.env.get(c.body.name)!, v.tag === 'VPi' ? 1 : 2) : `⟨${clo(c)}⟩`;
        return paren(`${pv(v.dom, v.tag === 'VPi' ? 2 : 3)} ${op} ${body}`, v.tag === 'VPi' ? 1 : 2);
      }
      return paren(`⟨(${v.name} : ${pv(v.dom, 0)}) ${op} ${clo(c)}⟩`, 4);
    }
    case 'VNeutral': {
      let s = v.head, p = 4;
      for (const e of v.spine) {
        const inner = p < 4 ? `(${s})` : s;
        switch (e.tag) {
          case 'EApp': s = `${p < 3 ? `(${s})` : s} ${pv(e.arg, 4)}`; p = 3; break;
          case 'EFst': s = `fst ${inner}`; p = 3; break;
          case 'ESnd': s = `snd ${inner}`; p = 3; break;
          case 'EAbsurd': s = `absurd ${inner}`; p = 3; break;
          case 'EElim': s = [constName(e.info), ...e.args.map((a) => pv(a, 4)), inner].join(' '); p = 3; break;
          case 'EIf': s = `if ${s} then ${pv(e.then, 0)} else ${pv(e.else, 0)}`; p = 0; break;
          case 'ENatRec': s = `natrec ${inner} of 0 ⇒ ${pv(e.zero, 1)} | succ ${e.succ.names[0]}, ${e.succ.names[1]} ⇒ ${clo(e.succ)}`; p = 0; break;
        }
      }
      return paren(s, p);
    }
  }
}
