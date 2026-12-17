# mc-hammer

[![CI](https://github.com/JLaumen/mc-hammer/actions/workflows/ci.yml/badge.svg)](https://github.com/JLaumen/mc-hammer/actions/workflows/ci.yml)

mc-hammer proves safety and liveness of AIGER circuits and SMV programs in Lean 4. It runs the rIC3 model checker and re-checks its answer in Lean: a SAFE certificate becomes nine SAT obligations whose LRAT proofs Lean's LRAT checker verifies, and a counterexample is replayed and checked against the circuit or program. The result is a kernel-checked theorem.

## Requirements

- Lean 4.37.1 (`lean-toolchain`) and Lake.
- [rIC3-mc-hammer](https://github.com/JLaumen/rIC3-mc-hammer), the submodule `rIC3`: `lake build` fetches it if the clone lacks it (`git clone --recurse-submodules` fetches it at once) and builds it with Cargo, which needs Rust, Clang (or `CC` and `CXX` naming another C and C++ compiler), CMake, and Make. mc-hammer runs `rIC3/target/release/ric3`, so run every command from the repository root.
- CaDiCaL. mc-hammer looks for it in the `sat.solver` option (`--solver` in the CLI), then beside the executable or in the Lean toolchain's `bin/`, then on `PATH`.
- Python 3 for `test.py`.

## Demo

```sh
lake build
lake lean AigerDemo.lean     # circuits: IsSafe, IsLive, IsUnsafe, IsNotLive
lake lean SmvDemo.lean       # programs: Correct, Incorrect, Satisfies, Violates (Peterson's mutual exclusion)
lake lean MachineDemo.lean   # machines written in Lean: Always, AlwaysUnder, Satisfies, Reaches, Violates
```

`examples/aiger` has the demo's circuits: a safe one (`philosophers.aag`, two dining philosophers), a live one (`arbiter.aag`, a two-client arbiter with two justice properties and a fairness constraint), and a counterexample of each (`arbiter_unsafe.aag`, `philosophers_naive.aag`). The other examples are small systems, one per file, each showing what the demos do not (`lake lean examples/smv/crossing.lean`):

| Example | System | Shows |
|---|---|---|
| `smv/crossing.lean` | a railway crossing | `G a → G b` proved, and refuted by a trace continued to a lasso |
| `smv/channel.lean` | the alternating bit protocol | fairness premises `G F p ∧ … → φ`, proved and refuted |
| `smv/scheduler.lean` | a round-robin scheduler of three tasks | specifications proved apart, a satisfied `G F c` as fairness |
| `smv/multiply.lean` | two multiplier pipelines | a specification (`smv_valid`) and a fact (`Initially`) proved in Lean |
| `smv/handshake.lean` | a client and a multiplier server (`handshake.smv`) | an `Invariant` proved in Lean; rIC3 takes over a minute without it |
| `smv/compose.lean` | a round-robin arbiter and two clients | a component in place of a program's assumptions |
| `smv/accounts.lean` | transfers between two accounts | `integer` variables: given and inferred bounds, `within`, a counterexample |
| `machine/lockstep.lean` | two 16-bit multipliers in lockstep | a fact proved in Lean |
| `machine/thermostat.lean` | a thermostat | `Int` and `Nat` fields, numbers in the input, `within` |
| `machine/tank.lean` | a tank and its valve | composition, for `Always` and `Satisfies`; `mc_hammer [defs]` |
| `machine/fifo.lean`, `regfile.lean`, `arbiter.lean` | a FIFO, a register file, a round-robin arbiter | sizes set by `local notation`, to scale them |

`lake lean` uses the precompiled tactics; `lake env lean` interprets them, which is much slower on large inputs.

## Usage

```lean
import MCHammer.ModelCheck
open MCHammer

def c : Aiger.Circuit := by load_aiger "model.aag"        -- ASCII or binary AIGER
theorem t : c.IsSafe ∧ c.IsLive := by mc_hammer

def P : Smv.Program := by load_smv "model.smv"
def Q : Smv.Program := smv {                               -- or SMV written in place
  MODULE main
  VAR x : boolean;
  ASSIGN init(x) := FALSE; next(x) := !x;
}
theorem u : P.Correct := by mc_hammer
theorem v : P.Violates (P.spec "name") := by mc_hammer
```

Lean machines (`Machine σ ι`, a reset and a transition function) over bit-representable types:

```lean
structure Fifo where
  head : BitVec 8
  count : BitVec 3

def m : Machine Fifo Bool := ⟨⟨0, 0⟩, fun s push => …⟩
theorem w : m.Always fun s _ => s.count ≤ 4 := by mc_hammer
theorem x : m.AlwaysUnder A G := by mc_hammer [helper₁, helper₂]   -- definitions to unfold
open Machine.Ltl in
theorem y : m.Satisfies (always (eventually (atom fun s _ => s.count = 0))) := by mc_hammer
theorem z : m.Reaches fun s _ => s.count > 3 := by mc_hammer      -- or `m.Violates φ`
theorem v : m.Always fun s _ => s.count ≠ 7 := by
  have := w                                                         -- a fact: an assumption
  mc_hammer
theorem u : room.Always fun s _ => s.temp ≤ 24 := by mc_hammer bounds [("temp", 17, 24)]  -- Int
theorem t : (m.compose c om oc).Always fun p _ => G p.1 … := by
  have := x                                                         -- checks only `c`
  mc_hammer
```

Circuit goals: `IsSafe`, `IsLive`, `IsSafe ∧ IsLive`, `IsUnsafe` (`¬ IsSafe`), `IsNotLive` (`¬ IsLive`). Program goals: `Correct`, `Incorrect` (`¬ Correct`), and for one specification `Satisfies` and `Violates` (`¬ Satisfies`).

Facts and specifications proved in Lean: in a goal `P.Correct`, a hypothesis that `c` holds in the first state of every run (`P.Initially c`), in every reachable state (`P.Invariant c`), on every step (`P.StepInvariant c`), or infinitely often on every fair run (`P.InfinitelyOften c`) adds `c` to `INIT`, `INVAR`, `TRANS`, or `FAIRNESS`, which keeps every run of `P`. A hypothesis `P.Satisfies s` removes `s` from what rIC3 checks and is a fact too: an invariant `p` goes to `INVAR`, a `G F c` puts `c` in `FAIRNESS`. When no specification is left, rIC3 does not run. `smv_valid` turns `P.Satisfies s`, for an invariant `p`, into `∀ t, P.Typed t → p.holdsAt t = true`. A `TRANS` fact rarely helps rIC3: the circuit lifts `TRANS` in a run's last state.

Machine goals: `m.Always G` (`G` holds of the state and input of every cycle of every run), `m.AlwaysUnder A G` (in every cycle up to which `A` has held, that cycle included), `m.Satisfies φ` (the LTL formula `φ : Machine.Ltl σ ι`, whose atoms read a cycle's state and input, holds on every run, liveness such as `G F p` or `G (p → F q)` included), their negations, `m.Reaches P` (some run reaches a cycle of which `P` holds, proved as `¬ m.Always fun s i => ¬ P s i`), and `m.Violates φ` (`¬ m.Satisfies φ`), for `m` that unfolds to `Machine.mk init next` over `BitVec`, `Bool`, `Unit`, `Int`, `Nat`, and products and structures of these. `mc_hammer` reflects the machine into terms over its packed state and input: it unfolds the definitions named in `mc_hammer [f, …]` and the head constants of `next`, `G`, `A`, and the atoms of `φ`, normalizes with `bv_decide`'s simp set (`bv_normalize`), and reads the result as bit-vector operations (`+ * / %`, bitwise and Boolean operators, shifts, rotations, `++`, `extractLsb'`, `replicate`, `==`, `<`, `getLsbD`, `if`) and numeric ones on `Int` and `Nat` (`+ - * / %` as Lean rounds them, `Nat` subtraction stopping at 0, `min`, `max`, negation, `< ≤ =`, `if`, a `Nat` as an `Int`, `toInt` and `toNat` of a word, `BitVec.ofInt`, `BitVec.ofNat`), the latter blasted exactly as programs' integers are (`Smv/Bits`). An `Int` or `Nat` field needs an interval, `mc_hammer bounds [("path", lo, hi), …]` with the field's path (`fst`, `snd` in a pair; `input`, `input.fst`, … in the input): it is stored in the bits the interval needs. rIC3 proves that no run leaves the intervals of the state, with the property (the bad bit also fires when the next state leaves them; for `φ`, in a safety run of its own), so an interval need only hold on the reachable states; `omega` or `grind` proves that the assumption `A` of `m.AlwaysUnder A G` keeps the input in its intervals in states in theirs, and a number in the input needs such a goal. `… within [("path", lo, hi), …]` adds a box of the state's numbers that rIC3 checks as an invariant in the same way, so the input's intervals need only follow in states in the box. A theorem `m.Always H` or `m.Satisfies ψ` in the local context, proved by `mc_hammer` or otherwise, is a fact: `H` joins the assumption, `G H` and `ψ` the antecedents of `φ`. A goal `Always`, `AlwaysUnder B`, or `Satisfies` about a composition `m.compose c om oc` (`Machine/Compose.lean`: `m`'s input completed by the Mealy output `oc` of `c`, `c`'s by the Moore output `om` of `m`) that reads `m`'s part follows from `m.AlwaysUnder A G` or `m.Satisfies (implies α φ)` in the local context and from `c`, fed `m`'s state, meeting `A` or `α`, which `mc_hammer` checks (`Machine.alwaysUnder_compose`, `Machine.satisfies_compose`), or from `m.Always G` or `m.Satisfies φ` alone; without such a hypothesis it is checked whole. Both parts cannot read each other's input in the same cycle: that loop has no meaning. The kernel checks the reflection lemmas, and rIC3 the circuit of the reflected machine (`Machine/Circuit.lean`, proved against the reflected terms); for `φ` it is a liveness circuit with the tableau of `¬ φ` that programs use (`Machine/Ltl.lean`), and for `G p`, `p` an atom, the safety circuit of `m.Always p`. A failed goal lists the run that violates it (a lasso for `φ`), its states and inputs shown with `Repr`. A negated goal, `Reaches`, or `Violates` is proved from that run: the kernel checks it against the machine (`Machine/Refute.lean`), adding no axiom. The reflection lemmas cost kernel time proportional to the transition function, so the route suits small and medium machines. Ported from hwlib's removed `MealyToBtor2`.

Composition goal: `(P.compose Q).Correct` for a component `Q`, which is `P` and `Q` together, with the variables of the same identifier shared, the constraints of both, and `P`'s specifications, without `P`'s assumptions about `Q`: its `INVAR` constraints that read a variable `Q` assigns. It is proved from `(P.guarantee Q).Correct` (`Q` meets the assumptions, which are its specifications there) and `(P.context Q).Correct` (`P` under its assumptions), one rIC3 run each; `Q` needs no specifications of its own. A shared variable has one type and is assigned by at most one of them, `Q` constrains none that `P` assigns, and `P` constrains those that `Q` assigns only in `INVAR` assumptions; a warning lists the constraints on variables that neither assigns, which the composition keeps as assumptions of its environment. A failed goal reports the violated property and shows a counterexample (an AIGER witness, or a NuSMV-style trace).

Unbounded integers: a program with an `integer` variable has no circuit. `mc_hammer bounds [("x", lo, hi), …]` proves `P.Correct` through `P.bound b`, the program with each `integer` variable in its interval, after proving in Lean that the intervals hold initially and that every step from them stays in them; an `integer` input (`IVAR`) needs its interval only in a state that a step leaves, which its guards must give (`P.Bounded b ib`, the bounds of state variables and of inputs, with names as numbers); `… within [(…)]` needs that only of the steps from that box, which rIC3 checks as an invariant (`P.Envelope b ib r`). `mc_hammer` proves this per bound, in parallel, by `simp` and `grind` (`smv_bounded`) on the program restricted to the `INIT` and `INVAR` constraints that mention the variable and its assignments, then also to the `TRANS` constraints that do (a bound that rests on an action's guard may need `within`); when they fail, prove it in a `have` before `mc_hammer bounds` (`smv_unfold P` replaces `P` by its literal program). `mc_hammer bounds` alone infers the bounds (`Smv/Infer.lean`, untrusted): intervals from the program's constants, propagated through the constraints to a fixpoint and capped past the last constant; it logs them, uses the reachable ones as `within`, and widens a capped bound and retries (up to five times) when rIC3 refutes `within` or finds no counterexample within the bounds. `examples/smv/accounts.lean` shows all three.

The command line model checks outside Lean, with the same checks but without a kernel proof: `lake exe mc-hammer model.aig` (or `program.smv`) runs rIC3 once (up to three times for `G a → G b`, as `mc_hammer` does) and checks its certificate (exit 0: safe and live, or correct) or its counterexample against the model or the program (exit 10); 1 means no answer, and it prints its phases' timings. `--each` checks each specification of a program on its own (the program with only that specification) and reports every one: exit 10 when one is violated, 1 when one is undecided. Given a witness, `lake exe mc-hammer model.aig witness.aig` checks that certificate and proves the model safe and live. `--unsafe` checks only the nine obligations, and `--dump` writes their CNFs (`--help` lists all options). Witness metadata (`<`/`=` symbol annotations, `MAPPING`/`INTERVENTION` comment blocks) is read the way Certifaiger reads it.

## What `mc_hammer` does

A goal becomes either a kernel-checked theorem, whose compiled checks are axioms of `nativeEqTrue` (Trust), or an error. Any other goal shape, or a target without a circuit or program, is an error that lists the supported goals.

| Input | Result |
|---|---|
| Circuit holds, SAFE certificate accepted | `IsSafe`/`IsLive` proved |
| Certificate rejected or ineligible (validation, eligibility, LRAT) | error `mc-hammer rejected the certificate: …` |
| `IsSafe` (`IsLive`) of a circuit without safety (justice) properties | proved vacuously without running rIC3; an info message says so |
| `IsUnsafe`/`IsNotLive` of such a circuit | error: vacuously safe (live) |
| Goal opposite to rIC3's verdict | error naming the goal to prove instead: for `IsSafe`/`IsLive`/`Satisfies`/`Correct`, the trace and the refutation that verifies it; for `IsUnsafe`/`IsNotLive`/`Violates`/`Incorrect`, the goal that verifies the certificate |
| rIC3 or CaDiCaL missing, crashing, or answering unknown, or a trace that the replay or the check rejects | error; no theorem |
| `P.Correct`/`P.Satisfies s`, all specifications decided and holding | proved; a program without specifications is vacuously correct (info message) |
| `P.Incorrect`/`P.Violates s`, a counterexample found | proved; the counterexample is checked against the program |
| LTL specification `G a → G b` (`a`, `b` without temporal operators, `a` optional) | checked as the invariant `b` of the states where `a` has held so far (`Program.safety`, `correct_of_safety`); a trace to it is continued by a second rIC3 run to a fair path where `a` holds on, a lasso checked against the program; when none exists (a deadlock), rIC3 runs again on the program without `safety` |
| A lone LTL specification `G F p ∧ … → φ` (also `G F a ∨ G F b`, as `G F (a ∨ b)`) | checked as `φ` with each `p` a fairness condition (`Program.fair`, `correct_of_fair`); a lasso is checked against the program's own specification |
| `P.Incorrect` of a program without specifications | error: vacuously correct |
| `P.Satisfies s` where `s` is not a specification of `P` | error listing the specifications |
| `P.Correct` with hypotheses `P.Satisfies s`, `P.Initially c`, … (Usage) | proved as `(Q.without [s₁, …]).Correct`, `Q` being `P` with each fact's `c` as a constraint |
| `(P.compose Q).Correct` | proved from `(P.guarantee Q).Correct` and `(P.context Q).Correct`; a failure of one is reported as for that goal; a composition that breaks the rules on shared variables (Usage) is an error |
| A program with an `integer` variable | `mc_hammer` error (the CLI exits with 2): no circuit stores an unbounded integer |
| `P.Correct` by `mc_hammer bounds b` (`… within r`), or `mc_hammer bounds` | proved through `P.bound b` once `smv_bounded` or a hypothesis proves `P.Bounded b ib` (`P.Envelope b ib r`), else an error; a bound of a name that is not an `integer` variable, an empty interval, or an `integer` variable without a bound (given or inferred) is an error |
| `P.Incorrect`/`P.Violates s` by `mc_hammer bounds b` or `mc_hammer bounds` | rIC3 checks `P.bound b`; the counterexample is checked against `P` |
| CTL specification (`SPEC`, `CTLSPEC`, or a CTL operator in `LTLSPEC`) | `load_smv` error: "CTL specifications are not supported" |
| Syntax, type, or assignment error in the SMV or AIGER file | `load_smv`/`smv { … }`/`load_aiger` error, no definition |

### Supported SMV

A `MODULE main` and the modules it instantiates (`x : M(a, b)` in `VAR`, flattened as NuSMV does), with `boolean`, range `a..b`, enumeration, and `integer` variables, `VAR`, `IVAR`, `DEFINE`, `CONSTANTS`, `ASSIGN`, `INIT`, `INVAR`, `TRANS`, `FAIRNESS`/`JUSTICE`, `INVARSPEC`, and `LTLSPEC` (future operators; `next(x)` reads the next state, as `X`). Expressions: Boolean operators, comparisons, `+ - * / mod`, `in`, `union`, `?:`, `case`, `toint`, `abs`, `max`, `min`, `count`. The parser rejects what NuSMV 2.7 rejects for syntax, types, and the assignment and input rules.

Not supported: words, arrays, `process`, `FROZENVAR`, `MDEFINE`, `COMPASSION`, past LTL, CTL, PSL, `COMPUTE`, specifications `IN` a module, and enumerations mixing integers and symbolic constants. NuSMV's runtime errors (out-of-type assignment, non-exhaustive `case`, division by zero) are not rejected: the semantics drops the states and steps where they occur, and division by zero gives `0` (`mod` by zero gives the dividend).

## Optimizations

Each was kept after an ablation, judged on time, then peak memory, then generated circuit sizes, then code size.

- **Certificates**: rIC3 writes the model's own gates into its certificates, which gate hashing merges with the model; the nine obligations share one hashed, constant-folding AND graph; the CNF encoding recognizes ITE and XOR gates and conjunction runs, keeps each root's cone of influence, uses Plaisted–Greenbaum polarity and dense numbering; the nine CNFs are solved and their proofs checked concurrently, each proof held only trimmed and serialized; vacuous goals skip rIC3.
- **Programs**: a `G a →` shared by the LTL specifications becomes `INVAR a`; definitions have no value where an invariant `x != c` or another definition rules the next state out (RERS's `error` outputs), and a side without a value takes the other's bits; a name that groups a table has its values renumbered so that alike rows get adjacent codes; definitions are split by name, inputs first, restricting nested rows, until no row has a value, and branches without a value on either side are dropped; walks visit shared subexpressions once (pointer-keyed tables) and run as compiled implementations proved equal to their definitions; small cases are folded; the invariant and LTL specifications of a program share one rIC3 run; LTL specifications `G a → G b` are checked as invariants with a monitor of `a`, a trace completed to a lasso by a second, small rIC3 run.
- **rIC3**: `general` checks several acceptance budgets at once, one IC3 worker each, and without fairness each justice group alone beside all groups together, merging the groups' certificates; the liveness portfolio runs `general` beside `rlive` and `l2s`.
- **Counterexamples**: checked natively, a circuit's trace on a trie of bit columns, a program's evaluating shared subexpressions once.
- **Tactic layer**: circuits and programs are quoted packed, a program's expressions as node tables that decode to shared objects; native phases run in tasks, outside `maxHeartbeats`; the coverage proofs of `mc_hammer bounds` run in parallel, one task per bound, and inference keys expressions by identity.
- **Machines**: the unfolded `pack`, `unpack`, and `valid` of the packing are built directly, not unfolded by `dsimp` (which grew as the square of the fields); the normal form is reified once per shared subterm, and each node is blasted once (`Term.share`), with one cache for the next-state word, the bad bit, the constraint, and the atoms of an LTL property; `m.Satisfies (G p)` goes through the safety circuit of `m.Always p`.
- **Parsers**: parallel lexing, operator tables, literal hot tokens, an interner keyed by an in-place hash.

## Trust

rIC3, CaDiCaL, the parsers, the packing encoders, and the readers of quoted terms are untrusted; a theorem rests on the specifications (`MCHammer/Aiger/Semantics.lean`, `MCHammer/Smv/Semantics.lean`, `MCHammer/Machine/Semantics.lean`), Lean's kernel, and the compiled checks, axioms of Lean's `nativeEqTrue` (the machinery of `native_decide`) that `#print axioms` lists. `ASSURANCE.md` gives the argument.

## Development

`python3 test.py` runs the checks (`--list` shows them). Each suite, `aiger`, `ltl`, and `machine` (naming one selects it), has two levels. Easy, the default, runs the suite's demo and examples through `mc_hammer`. Correctness (`--level correctness`) tests what easy does not reach: the Lean unit tests (`lake exe tests aiger|ltl`: the readers and the inputs they reject, the packed forms of circuits and programs, `Aig` builders and `Smv/Bits` expressions, the CNF encoding against CaDiCaL, checker input and small certificates), the `mc-hammer` CLI (accepts rIC3 certificates, rejects a mismatched witness, model checks circuits and programs), `mc_hammer` failing closed (an unsafe circuit, a violated LTL specification, compositions that break their rules, machine goals that do not hold or do not reflect), and the depth-40 DEFINE chain (sharing). The demos, examples, and the chain run in an 8 GB, 900 s systemd scope where `systemd-run` exists. CI (`.github/workflows/ci.yml`) runs both levels on every push and pull request, after Ruff (`ruff format --check` and `ruff check`, configured in `ruff.toml`) on `test.py`.

`load_aiger`, `load_smv`, and `mc_hammer` print the time of each phase and the sizes of the target, of rIC3's answer, and of the proof term. `python3 test.py profile` measures the demos and examples with them (`--repeat N` for medians, `--csv` for a table) and times the checker alone on rIC3's certificates of the example circuits; `--compare` compares two such tables. `lake exe tests sizes FILE…` prints the generated sizes of programs and circuits.

The library is `MCHammer/`: `Aiger/` (circuits, reader, semantics), `Aig` and `Cnf` (AND graphs and their proved CNF encoding), `Obligations/` and `Checker` (the nine certificate obligations and their soundness), `LRAT` and `Solver` (CaDiCaL and LRAT checking), `Counterexample/` (traces and their checks), `Smv/` (the SMV language, its semantics, and the verified translation to circuits), `Machine/` (Lean machines and their circuits), and `ModelCheck/` with `ModelCheck.lean` (the tactics). `Main.lean` is the CLI, `MCHammer/Tests/` the Lean unit tests.

## License

Apache-2.0 (`LICENSE`).
