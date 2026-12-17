import { describe, expect, it } from 'vitest';
import { SESS_EXAMPLES, sessExampleById } from './examples';
import { checkSessionsSource, dual, Env, parseSType, parseSessions, printLinear, printSType, protocolText, runSessionsSource, runText, tryParseSessions, type Mode } from './sessions';

const src = (id: string) => sessExampleById(id)!.source;
/** Each procedure: ✓, or ✗ and its errors. */
const verdicts = (s: string, mode: Mode = 'sessions') => Object.fromEntries(checkSessionsSource(s, mode)
  .map((r) => [r.proc.name, r.ok ? '✓' : `✗ ${r.errors.map((e) => `${e.line}: ${e.message}`).join(' / ')}`]));
const steps = (s: string, proc: string) => protocolText(checkSessionsSource(s).find((r) => r.proc.name === proc)!);

describe('chapter 27: session types', () => {
  it('parses and prints protocols, their duals and their linear-logic reading', () => {
    const T = parseSType('&{add: ?Int. ?Int. !Int. end, quit: end}');
    expect(printSType(T)).toBe('&{add: ?Int. ?Int. !Int. end, quit: end}');
    expect(printSType(dual(T))).toBe('+{add: !Int. !Int. ?Int. end, quit: end}');
    expect(printSType(dual(dual(T)))).toBe(printSType(T));
    expect(printSType(dual(parseSType('&{next: ?Int. Sum, total: !Int. end}')))).toBe('+{next: !Int. dual Sum, total: ?Int. end}');
    expect(printLinear(parseSType('&{next: ?Int. Sum, total: !Int. end}'))).toBe('(Int ⅋ Sum) & (Int ⊗ 1)');
    expect(printLinear(parseSType('!Int. ?Bool. end'))).toBe('Int ⊗ (Bool ⅋ 1)');
    expect(printLinear(parseSType('&{add: ?Int. ?Int. !Int. end, quit: end}'))).toBe('(Int ⅋ Int ⅋ (Int ⊗ 1)) & 1');
  });

  it('equality of recursive protocols is coinductive', () => {
    const p = parseSessions('type A = !Int. A; type B = !Int. !Int. B; type C = ?Int. C;');
    const env = new Env(p.types);
    const S = (s: string) => parseSType(s);
    expect(env.equal(S('A'), S('B'))).toBe(true);
    expect(env.equal(S('A'), S('!Int. A'))).toBe(true);
    expect(env.equal(S('dual A'), S('C'))).toBe(true);
    expect(env.equal(S('A'), S('C'))).toBe(false);
  });

  it('rejects types that never say what to do, and unknown names', () => {
    const e = (s: string) => { const r = tryParseSessions(s); return r.ok ? 'ok' : `${r.error.line}: ${r.error.message}`; };
    expect(e('type X = X;')).toBe('1: the type X never says what to do: it unfolds to itself forever');
    expect(e('type X = dual Y;\ntype Y = X;')).toBe('1: the type X never says what to do: it unfolds to itself forever');
    expect(e('proc p(c : Nope) { close c; }')).toBe('1: unknown type Nope');
  });

  it('every example: which procedures pass, and the errors the chapter quotes', () => {
    for (const e of SESS_EXAMPLES) for (const m of ['sessions', 'tree'] as const) expect(() => checkSessionsSource(e.source, m)).not.toThrow();
    expect(verdicts(src('sess-calc'))).toEqual({ server: '✓', client: '✓', main: '✓' });
    expect(verdicts(src('sess-bugs'))).toEqual({
      server: '✓',
      tooEarly: '✗ 26: c is at !Int. !Int. ?Int. end: the next step is to send an Int, not to receive',
      notANumber: '✗ 32: c must send an Int here, but true is a Bool',
      noSuchChoice: '✗ 38: c can choose add, neg, quit, not mul',
      leaves: "✗ 45: c is still at ?Int. end at the end of leaves: its session isn't finished (next: receive an Int). A channel end must be used until it's closed, or given to another procedure",
      twice: '✗ 50: cannot use c: it was closed on line 49',
    });
    expect(verdicts(src('sess-wrong'))).toEqual({ server: '✓', client: '✗ 28: c is at ?Int. end: the next step is to receive an Int, not to send', main: '✓' });
    expect(verdicts(src('sess-loop'))).toEqual({ adder: '✓', count: '✓', main: '✓' });
    for (const id of ['sess-deadlock', 'sess-false-alarm']) expect(Object.values(verdicts(src(id))).every((v) => v === '✓'), id).toBe(true);
    expect(verdicts(src('sess-pipeline'), 'tree')).toEqual({ produce: '✓', double: '✓', consume: '✓', main: '✓' });
  });

  it('the tree check', () => {
    expect(verdicts(src('sess-deadlock'), 'tree').main).toBe('✗ 20: left would share 2 channels with this process (a–b, c–d): in a tree of processes, two processes share at most one channel');
    expect(verdicts(src('sess-false-alarm'), 'tree').main).toBe('✗ 21: ping would share 2 channels with this process (a–b, c–d): in a tree of processes, two processes share at most one channel');
    expect(verdicts(src('sess-calc'), 'tree')).toEqual({ server: '✓', client: '✓', main: '✓' });
    const self = `
proc main() {
  new (a, b) : !Int. end;
  send a 1;
  x := recv b;
  close a;
  close b;
}`;
    expect(verdicts(self, 'tree').main).toBe('✗ 4: a and b are the two ends of one channel, and this process holds both: it would talk to itself. In a tree of processes, give one end to a spawned process first');
    expect(verdicts(self).main).toBe('✓');
    expect(runText(runSessionsSource(self)).at(-1)).toBe('Every process finished, and every session was closed');
  });

  it('the protocol steps of a procedure', () => {
    expect(steps(src('sess-calc'), 'client')).toEqual([
      '25 proc client(c : dual Calc)  ⟶  c: dual Calc',
      '26   select c add;  ⟶  c: !Int. !Int. ?Int. end',
      '27   send c 2;  ⟶  c: !Int. ?Int. end',
      '28   send c 3;  ⟶  c: ?Int. end',
      '29   r := recv c;  ⟶  c: end',
      '30   print r;  ⟶  c: end',
      '31   close c;  ⟶  c: closed on line 31',
      '32 }  ⟶  c: closed on line 31',
    ]);
    expect(steps(src('sess-loop'), 'adder')).toEqual([
      '5 proc adder(c : Sum, acc : Int)  ⟶  c: Sum',
      '6   offer c {  ⟶  c: Sum',
      '7     next =>  ⟶  c: ?Int. Sum',
      '8       x := recv c;  ⟶  c: Sum',
      '9       adder(c, acc + x);  ⟶  c: given to adder on line 9',
      '11     total =>  ⟶  c: !Int. end',
      '12       send c acc;  ⟶  c: end',
      '13       close c;  ⟶  c: closed on line 13',
      '15   }  ⟶  c: finished in every branch of the offer',
      '16 }  ⟶  c: finished in every branch of the offer',
    ]);
  });

  it('runs the examples', () => {
    expect(runText(runSessionsSource(src('sess-calc')))).toEqual([
      'main: creates a channel: a and b',
      'main: spawns server(a)',
      'main: chooses add on b',
      'server: is told add on a',
      'main: sends 2 on b',
      'server: receives 2 on a',
      'main: sends 3 on b',
      'server: receives 3 on a',
      'server: sends 5 on a',
      'main: receives 5 on b',
      'server: closes a',
      'main: prints 5',
      'main: closes b',
      'Every process finished, and every session was closed',
    ]);
    expect(runText(runSessionsSource(src('sess-wrong'))).at(-1)).toBe('Went wrong at line 17: server closes a, but the value 4 is waiting there, unread');
    expect(runSessionsSource(src('sess-loop')).printed).toEqual(['10']);
    expect(runText(runSessionsSource(src('sess-deadlock'))).at(-1)).toBe('Deadlock: every process is waiting. main waits to receive on c (line 11); left waits to receive on a (line 4).');
    expect(runText(runSessionsSource(src('sess-false-alarm'))).at(-1)).toBe('Every process finished, and every session was closed');
    const p = runSessionsSource(src('sess-pipeline'));
    expect(p.printed).toEqual(['2', '4', '6']);
    expect(p.outcome).toBe('done');
    expect(p.links.map((l) => `${l.a}–${l.b}: ${p.threads[l.threadA]}, ${p.threads[l.threadB]}`)).toEqual(['p–q: produce, double', 'r–s: double, main']);
  });

  it('stops a run that goes on forever', () => {
    const r = runSessionsSource('type L = !Int. L;\nproc f(c : L) { send c 1; f(c); }\nproc g(c : dual L) { x := recv c; g(c); }\nproc main() { new (a, b) : L; spawn f(a); g(b); }', { maxSteps: 200 });
    expect(r.outcome).toBe('limit');
  });

  it('solutions to the exercises', () => {
    // Exercise 2: a guessing game.
    const game = `
type Game = &{guess: ?Int. +{low: Game, high: Game, right: end}, quit: end};

proc host(c : Game, secret : Int) {
  offer c {
    guess => {
      g := recv c;
      if g < secret {
        select c low;
        host(c, secret);
      } else {
        if g > secret {
          select c high;
          host(c, secret);
        } else {
          select c right;
          close c;
        }
      }
    }
    quit => {
      close c;
    }
  }
}

proc player(c : dual Game, g : Int) {
  select c guess;
  send c g;
  offer c {
    low => {
      player(c, g + 1);
    }
    high => {
      player(c, g - 1);
    }
    right => {
      print g;
      close c;
    }
  }
}

proc main() {
  new (a, b) : Game;
  spawn host(a, 3);
  player(b, 0);
}
`;
    expect(verdicts(game, 'tree')).toEqual({ host: '✓', player: '✓', main: '✓' });
    expect(runSessionsSource(game).printed).toEqual(['3']);
    // Forgetting a branch of the offer.
    expect(verdicts(game.replace(/    high => \{\n      player\(c, g - 1\);\n    \}\n/, '')).player).toBe('✗ 30: the offer on c has no branch for high: the other end may choose it');
    // Exercise 3: the deadlock fixed with one channel.
    const fix = `
proc left(a : ?Int. !Int. end) {
  x := recv a;
  send a x + 1;
  close a;
}

proc right(b : !Int. ?Int. end) {
  send b 1;
  y := recv b;
  print y;
  close b;
}

proc main() {
  new (a, b) : ?Int. !Int. end;
  spawn left(a);
  right(b);
}
`;
    expect(verdicts(fix, 'tree')).toEqual({ left: '✓', right: '✓', main: '✓' });
    expect(runSessionsSource(fix).printed).toEqual(['2']);
    // Both waiting first: rejected by duality, since one end's ?Int must be the other's !Int.
    expect(verdicts(fix.replace('proc right(b : !Int. ?Int. end) {\n  send b 1;\n  y := recv b;', 'proc right(b : ?Int. !Int. end) {\n  y := recv b;\n  send b 1;')).main)
      .toBe('✗ 18: right expects b at ?Int. !Int. end, but b is at !Int. ?Int. end');
  });

  it('runs a program the checker rejects, and reports what goes wrong', () => {
    const bugs = src('sess-bugs') + '\nproc main() {\n  new (a, b) : Calc;\n  spawn server(a);\n  tooEarly(b);\n}\n';
    expect(runText(runSessionsSource(bugs)).at(-1)).toBe('Deadlock: every process is waiting. main waits to receive on b (line 26); server waits to receive on a (line 8).');
  });
});
