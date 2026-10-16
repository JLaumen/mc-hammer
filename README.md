# mc-hammer

mc-hammer proves safety and liveness of AIGER circuits in Lean 4. It runs the rIC3 model checker and re-checks its answer in Lean: a SAFE certificate becomes nine SAT obligations whose LRAT proofs Lean's LRAT checker verifies, and a counterexample is replayed and checked against the circuit. The result is a kernel-checked theorem.

## Requirements

- Lean 4.37.1 (`lean-toolchain`) and Lake.
- [rIC3-mc-hammer](https://github.com/JLaumen/rIC3-mc-hammer), the submodule `rIC3`: `lake build` fetches it if the clone lacks it (`git clone --recurse-submodules` fetches it at once) and builds it with Cargo, which needs Rust, Clang (or `CC` and `CXX` naming another C and C++ compiler), CMake, and Make. mc-hammer runs `rIC3/target/release/ric3`, so run every command from the repository root.
- CaDiCaL. mc-hammer looks for it in the `sat.solver` option (`--solver` in the CLI), then beside the executable or in the Lean toolchain's `bin/`, then on `PATH`.
- Python 3 for `test.py`.

## Demo

```sh
lake build
lake lean AigerDemo.lean     # circuits: IsSafe, IsLive, IsUnsafe, IsNotLive
```

`examples/aiger` has the demo's circuits: a safe one (`philosophers.aag`, two dining philosophers), a live one (`arbiter.aag`, a two-client arbiter with two justice properties and a fairness constraint), and a counterexample of each (`arbiter_unsafe.aag`, `philosophers_naive.aag`).

`lake lean` uses the precompiled tactics; `lake env lean` interprets them, which is much slower on large inputs.

## Usage

```lean
import MCHammer.ModelCheck
open MCHammer

def c : Aiger.Circuit := by load_aiger "model.aag"        -- ASCII or binary AIGER
theorem t : c.IsSafe ∧ c.IsLive := by mc_hammer
```

Circuit goals: `IsSafe`, `IsLive`, `IsSafe ∧ IsLive`, `IsUnsafe` (`¬ IsSafe`), `IsNotLive` (`¬ IsLive`).

The command line checks a Certifaiger witness outside Lean: `lake exe mc-hammer model.aig witness.aig` checks that certificate and proves the model safe and live. `--unsafe` checks only the nine obligations, and `--dump` writes their CNFs (`--help` lists all options). Witness metadata (`<`/`=` symbol annotations, `MAPPING`/`INTERVENTION` comment blocks) is read the way Certifaiger reads it.

## What `mc_hammer` does

A goal becomes either a kernel-checked theorem, whose compiled checks are axioms of `nativeEqTrue` (Trust), or an error. Any other goal shape, or a target without a circuit, is an error that lists the supported goals.

| Input | Result |
|---|---|
| Circuit holds, SAFE certificate accepted | `IsSafe`/`IsLive` proved |
| Certificate rejected or ineligible (validation, eligibility, LRAT) | error `mc-hammer rejected the certificate: …` |
| `IsSafe` (`IsLive`) of a circuit without safety (justice) properties | proved vacuously without running rIC3; an info message says so |
| `IsUnsafe`/`IsNotLive` of such a circuit | error: vacuously safe (live) |
| Goal opposite to rIC3's verdict | error naming the goal to prove instead: for `IsSafe`/`IsLive`, the trace and the refutation that verifies it; for `IsUnsafe`/`IsNotLive`, the goal that verifies the certificate |
| rIC3 or CaDiCaL missing, crashing, or answering unknown, or a trace that the replay or the check rejects | error; no theorem |
| Syntax error in the AIGER file | `load_aiger` error, no definition |

## Optimizations

Each was kept after an ablation, judged on time, then peak memory, then generated circuit sizes, then code size.

- **Certificates**: rIC3 writes the model's own gates into its certificates, which gate hashing merges with the model; the nine obligations share one hashed, constant-folding AND graph; the CNF encoding recognizes ITE and XOR gates and conjunction runs, keeps each root's cone of influence, uses Plaisted–Greenbaum polarity and dense numbering; the nine CNFs are solved and their proofs checked concurrently, each proof held only trimmed and serialized; vacuous goals skip rIC3.
- **rIC3**: `general` checks several acceptance budgets at once, one IC3 worker each, and without fairness each justice group alone beside all groups together, merging the groups' certificates; the liveness portfolio runs `general` beside `rlive` and `l2s`.
- **Counterexamples**: checked natively, the trace on a trie of bit columns.
- **Tactic layer**: circuits are quoted packed; native phases run in tasks, outside `maxHeartbeats`.

## Trust

rIC3, CaDiCaL, the parsers, the packing encoders, and the readers of quoted terms are untrusted; a theorem rests on the specifications (`MCHammer/Aiger/Semantics.lean`), Lean's kernel, and the compiled checks, axioms of Lean's `nativeEqTrue` (the machinery of `native_decide`) that `#print axioms` lists. `ASSURANCE.md` gives the argument.

## Development

`python3 test.py` runs the checks (`--list` shows them). The suite `aiger` has two levels. Easy, the default, runs the suite's demo and examples through `mc_hammer`. Correctness (`--level correctness`) tests what easy does not reach: the Lean unit tests (`lake exe tests aiger`: the reader and the inputs it rejects, the packed form of circuits, `Aig` builders, the CNF encoding against CaDiCaL, checker input and small certificates), the `mc-hammer` CLI (accepts rIC3 certificates, rejects a mismatched witness), and `mc_hammer` failing closed on an unsafe circuit. The demo and examples run in an 8 GB, 900 s systemd scope where `systemd-run` exists.

`load_aiger` and `mc_hammer` print the time of each phase and the sizes of the target, of rIC3's answer, and of the proof term. `python3 test.py profile` measures the demos and examples with them (`--repeat N` for medians, `--csv` for a table) and times the checker alone on rIC3's certificates of the example circuits; `--compare` compares two such tables. `lake exe tests sizes FILE…` prints the generated sizes of circuits.

The library is `MCHammer/`: `Aiger/` (circuits, reader, semantics), `Aig` and `Cnf` (AND graphs and their proved CNF encoding), `Obligations/` and `Checker` (the nine certificate obligations and their soundness), `LRAT` and `Solver` (CaDiCaL and LRAT checking), `Counterexample/` (traces and their checks), and `ModelCheck/` with `ModelCheck.lean` (the tactics). `Main.lean` is the CLI, `MCHammer/Tests/` the Lean unit tests.

## License

Apache-2.0 (`LICENSE`).
