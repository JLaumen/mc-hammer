# Reference

How to state properties, what `mc_hammer` accepts, and the command line. The [README](../README.md) covers installation and first examples; [Assurance](assurance.md) explains what the theorems rely on.

- [Goals](#goals)
- [SMV programs](#smv-programs)
- [Lean machines](#lean-machines)
- [When `mc_hammer` fails](#when-mc_hammer-fails)
- [Command line](#command-line)
- [Settings](#settings)

## Goals

`mc_hammer` proves the goal or fails with an error; it never leaves a partial proof.

### Circuits

Load a circuit `c` with `load_aiger "file.aag"` (ASCII or binary).

| Goal | Meaning |
| --- | --- |
| `c.IsSafe` | No reachable state violates a bad-state property. In a circuit without bad-state properties, the outputs are the bad-state properties. |
| `c.IsLive` | No infinite run satisfies all signals of a justice property and all fairness constraints infinitely often. |
| `c.IsSafe ∧ c.IsLive` | Both. |
| `c.IsUnsafe`, or `¬ c.IsSafe` | A bad state is reachable. |
| `c.IsNotLive`, or `¬ c.IsLive` | Some infinite run violates `IsLive`. |

### Programs

Load a program `P` with `load_smv "file.smv"`, or write it in place with `smv { … }`. A specification `s` is `P.spec "name"`, `.invar i`, or `.ltl i`, where `i` counts the `INVARSPEC`s or `LTLSPEC`s from 0.

| Goal | Meaning |
| --- | --- |
| `P.Correct` | Every specification holds. |
| `P.Satisfies s` | Specification `s` holds. |
| `P.Incorrect`, or `¬ P.Correct` | Some specification is violated. |
| `P.Violates s`, or `¬ P.Satisfies s` | Specification `s` is violated. |
| `(P.compose Q).Correct` | `P` is correct when it runs together with `Q`; see [composition](#composition). |

### Machines

A machine `m : Machine σ ι` is a pair `⟨init, next⟩` with `init : σ` and `next : σ → ι → σ`. Properties read the state `s` and the input `i` of a cycle.

| Goal | Meaning |
| --- | --- |
| `m.Always G` | `G s i` holds in every cycle of every run. |
| `m.AlwaysUnder A G` | `G s i` holds in every cycle, as long as `A s i` has held in all cycles so far, including that one. |
| `m.Satisfies φ` | The LTL formula `φ` holds on every run. |
| `m.Reaches P` | Some run reaches a cycle in which `P s i` holds. |
| `m.Violates φ`, or `¬ m.Satisfies φ` | Some run violates `φ`. |
| `¬ m.Always G`, `¬ m.AlwaysUnder A G` | Some run violates the property. |

LTL formulas are built from `atom fun s i => …` with `not`, `and`, `or`, `implies`, `iff`, `next`, `eventually`, `always`, `until`, and `release`, in the namespace `Machine.Ltl`.

## SMV programs

### Using facts proved in Lean

When the goal is `P.Correct`, `mc_hammer` uses these hypotheses from the local context. Prove them by hand, or with an earlier `mc_hammer`:

| Hypothesis | Used as |
| --- | --- |
| `P.Satisfies s` | `s` no longer has to be checked. An invariant `p` also becomes `INVAR p`, and `G F c` becomes `FAIRNESS c`. |
| `P.Initially c` | `INIT c` |
| `P.Invariant c` | `INVAR c` |
| `P.StepInvariant c` | `TRANS c`; this rarely helps rIC3 |
| `P.InfinitelyOften c` | `FAIRNESS c` |

To prove an invariant specification in Lean, start with `smv_valid`. It reduces `P.Satisfies s` to `∀ t, P.Typed t → p.holdsAt t = true`: the invariant `p` holds in every state that respects the variable types. See [`multiply.lean`](../examples/smv/multiply.lean).

### Composition

`P.compose Q` runs two programs together. Variables with the same name are shared. `P` may make assumptions about the variables of `Q` with `INVAR`; the composition replaces these assumptions by `Q` itself. It keeps the specifications of `P`.

For `(P.compose Q).Correct`, `mc_hammer` checks each program on its own: `Q` meets the assumptions (`(P.guarantee Q).Correct`), and `P` is correct under them (`(P.context Q).Correct`). See [`compose.lean`](../examples/smv/compose.lean). The rules are:

- Shared variables have the same type in both programs, and at most one of the programs assigns them.
- `Q` does not constrain variables that `P` assigns.
- `P` constrains variables that `Q` assigns only with `INVAR`.
- Constraints on variables that neither program assigns remain assumptions about the environment. `mc_hammer` warns about them.

### Unbounded integers

A program with variables of type `integer` needs an interval for each of them:

- **`mc_hammer bounds [("x", lo, hi), …]`** uses the given intervals. Lean proves that the variables start in them and that no step leaves them. For an input (`IVAR`), the step's guards have to imply the interval.
- **`mc_hammer bounds […] within [("x", lo, hi), …]`** helps when a step from some unreachable state does leave the intervals. rIC3 proves that the program stays in the smaller box `within`, and Lean then only considers steps from that box.
- **`mc_hammer bounds`** finds intervals by itself and reports them.

This proves `P.Correct`, but not `P.Satisfies s`. `P.Incorrect` and `P.Violates s` work too: the counterexample is checked against the original program. See [`accounts.lean`](../examples/smv/accounts.lean).

If Lean cannot prove the intervals, prove `P.Bounded b ib` or `P.Envelope b ib r` yourself in a `have` before `mc_hammer bounds`. The tactics `smv_unfold P` and `smv_bounded` help with that.

### Supported SMV

The syntax, typing, and assignment rules are those of NuSMV 2.7. They also apply to a `DEFINE` that nothing uses.

| | Supported | Not supported |
| --- | --- | --- |
| Structure | `MODULE main` and modules with parameters | `process` |
| Types | `boolean`, ranges `a..b`, enumerations, `integer` | words, arrays, enumerations that mix integers and symbols |
| Sections | `VAR`, `IVAR`, `DEFINE`, `CONSTANTS`, `ASSIGN`, `INIT`, `INVAR`, `TRANS`, `FAIRNESS`, `JUSTICE` | `FROZENVAR`, `MDEFINE`, `COMPASSION` |
| Specifications | `INVARSPEC`, `LTLSPEC` with future operators | CTL, past operators, PSL, `COMPUTE`, specifications `IN` a module |
| Expressions | Boolean operators, comparisons, `+`, `-`, `*`, `/`, `mod`, `in`, `union`, `?:`, `case`, `toint`, `abs`, `max`, `min`, `count` | |

In an `LTLSPEC`, `next(x)` means `X`.

Some errors that NuSMV reports at run time are not reported here:

- States and steps in which a variable is assigned a value outside its type, or in which no condition of a `case` holds, are excluded from the program's behaviour.
- `/` and `mod` round toward zero. `x / 0` is `0`, and `x mod 0` is `x`.

## Lean machines

### What a machine may contain

The state and the input are built from `BitVec`, `Bool`, `Unit`, `Int`, `Nat`, pairs, and structures. The transition function and the properties may use:

- **Bit-vectors and Booleans**: `+`, `*`, `/`, `%`, bitwise and Boolean operators, shifts, rotations, `++`, `extractLsb'`, `replicate`, `getLsbD`, `==`, `<`, `if`.
- **`Int` and `Nat`**: `+`, `-`, `*`, `/`, `%`, `min`, `max`, negation, `<`, `≤`, `=`, `if`, and conversions between `Nat`, `Int`, and `BitVec`. They behave as in Lean; for example, subtraction on `Nat` stops at 0.

`mc_hammer` unfolds the functions at the head of the transition function and the properties. List other definitions that it has to unfold: `mc_hammer [f, g]`. Large transition functions take longer to check.

### Bounds for `Int` and `Nat`

Every `Int` or `Nat` field needs an interval: `mc_hammer bounds [("field", lo, hi), …]`. Write `fst` and `snd` for the parts of a pair, `input`, `input.fst`, … for inputs, and `""` if the whole state is a number.

- rIC3 proves the intervals of state fields along with the property, so they only have to hold in reachable states.
- Numbers in the input need a goal `m.AlwaysUnder A G` whose assumption `A` implies their intervals. `omega` or `grind` proves this. If it only holds in some states, describe them with `within [("field", lo, hi), …]`, which rIC3 checks as well.

See [`thermostat.lean`](../examples/machine/thermostat.lean).

### Using facts and composition

Hypotheses `m.Always H` and `m.Satisfies ψ` in the local context are used as assumptions. See [`lockstep.lean`](../examples/machine/lockstep.lean).

`m.compose c om oc` connects two machines: `c` reads the output `om` of `m`'s state, and `m` reads the output `oc` of `c`. To prove a property of `m`'s part of the composition, first prove it for `m` alone under an assumption, as `m.AlwaysUnder A G` or `m.Satisfies (implies α φ)`. With that hypothesis in the context, `mc_hammer` only checks that `c` meets the assumption. Without it, `mc_hammer` checks the whole composition. See [`tank.lean`](../examples/machine/tank.lean).

## When `mc_hammer` fails

| Situation | What to do |
| --- | --- |
| The property is violated | The error shows a counterexample. Fix the model or the property, or state the opposite goal. |
| You state a violation, but the property holds | The error names the goal that can be proved. |
| rIC3 finds no answer | Add facts or bounds, split the specifications, or use composition. |
| An `integer`, `Int`, or `Nat` has no bound | Use `mc_hammer bounds`. |
| A machine uses a definition that was not unfolded | Add it: `mc_hammer [f]`. |
| rIC3 or CaDiCaL is not found | Run `lake build`, or see [Settings](#settings). |
| `mc-hammer rejected the certificate` | rIC3's proof was not accepted, so there is no theorem. Please report this. |

If a circuit or program has no property of the kind in the goal, the goal holds trivially. `mc_hammer` proves it and says so.

Two forms of `LTLSPEC` are checked in a faster way: `G a → G b`, where `a` and `b` have no temporal operators, and, as the only specification, `G F p ∧ … → φ`. If you can choose, use these forms.

## Command line

```sh
lake exe mc-hammer [options] <model.aag|model.aig|program.smv>
lake exe mc-hammer [options] <model.aag|model.aig> <witness.aag|witness.aig>
```

The first form runs rIC3 and checks its answer. The second form checks an existing [Certifaiger](https://github.com/Froleyks/certifaiger) witness without running rIC3. Files ending in `.smv` or `.nusmv` are read as SMV programs, all others as AIGER.

| Option | Effect |
| --- | --- |
| `--each` | Check each specification of an SMV program separately |
| `--solver <path>` | Use this SAT solver |
| `--print-model <path>` | Also write the AIGER model in ASCII (not for SMV programs) |
| `--version`, `--help` | Print the version or the usage |

These options need a witness:

| Option | Effect |
| --- | --- |
| `--print-witness <path>` | Also write the witness in ASCII |
| `--unsafe` | Check only the nine proof obligations, not that they make the model safe and live |
| `--dump [prefix]` | Write the nine obligations to `<prefix>reset.cnf`, …, `<prefix>consistent.cnf`, and stop |

| Exit code | Meaning |
| --- | --- |
| `0` | The model is safe and live, the program is correct, or the witness is valid |
| `10` | A property is violated, and the counterexample was checked |
| `1` | No answer: undecided, a tool failed, or a certificate was rejected |
| `2` | Wrong usage or unreadable input, including a program with unbounded integers |

With `--each`, the exit code is `1` if a specification is undecided, and otherwise `10` if one is violated.

## Settings

| Setting | Effect |
| --- | --- |
| Environment variable `MC_HAMMER_RIC3` | The `ric3` binary to use. If the file exists, `lake build` does not install rIC3. |
| `set_option sat.solver "path"` | The SAT solver that `mc_hammer` uses; it must be compatible with CaDiCaL. On the command line, use `--solver`. |

Without these settings, mc-hammer uses the `ric3` that `lake build` installed, or else the one on `PATH`. The SAT solver is the CaDiCaL that comes with Lean, or else `cadical` on `PATH`.
