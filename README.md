# mc-hammer

[![CI](https://github.com/JLaumen/mc-hammer/actions/workflows/ci.yml/badge.svg)](https://github.com/JLaumen/mc-hammer/actions/workflows/ci.yml)
[![License](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)

`mc-hammer` is a model checker for Lean 4. Its tactic `mc_hammer` proves or refutes safety and liveness properties of:

- hardware circuits in the [AIGER](https://fmv.jku.at/aiger/) format,
- SMV programs, in a subset of the NuSMV language,
- state machines written in Lean.

The model checker [rIC3-mc-hammer](https://github.com/JLaumen/rIC3-mc-hammer) searches for the answer, and Lean checks its proof or counterexample. The result is an ordinary Lean theorem, and you do not have to trust the model checker.

## Install

You need Linux or macOS, `curl`, `tar`, and Lean 4.37.1, which [elan](https://github.com/leanprover/elan) installs for you.

To use mc-hammer in your own project, set its `lean-toolchain` to `leanprover/lean4:v4.37.1` and add this to `lakefile.toml`:

```toml
[[require]]
name = "mc-hammer"
git = "https://github.com/JLaumen/mc-hammer"
rev = "v4.37.1"
```

or this to `lakefile.lean`:

```lean
require «mc-hammer» from git
  "https://github.com/JLaumen/mc-hammer" @ "v4.37.1"
```

Then run `lake build`. To try mc-hammer on its own instead:

```sh
git clone https://github.com/JLaumen/mc-hammer
cd mc-hammer
lake build
```

`lake build` also downloads rIC3. If the download does not work on your system, it builds rIC3 from source, which needs `git`, Rust 1.89 or newer, Clang (or another C/C++ compiler, set with `CC` and `CXX`), CMake, and Make.

## Use

Import `MCHammer.ModelCheck`, state the property as a theorem, and prove it with `mc_hammer`. If the property does not hold, the tactic fails and shows a counterexample. Each kind of input also has a goal that states the violation.

Run a file with `lake lean File.lean`. Avoid `lake env lean`, which is much slower.

### AIGER circuits

```lean
import MCHammer.ModelCheck
open MCHammer

def arbiter : Aiger.Circuit := by load_aiger "examples/aiger/arbiter.aag"

theorem arbiter_ok : arbiter.IsSafe ∧ arbiter.IsLive := by mc_hammer
```

The goals `IsUnsafe` and `IsNotLive` state that a property is violated. [`AigerDemo.lean`](AigerDemo.lean) shows all of them.

### SMV programs

```lean
import MCHammer.ModelCheck
open MCHammer

def toggle : Smv.Program := smv {
  MODULE main
  VAR x : boolean;
  ASSIGN init(x) := FALSE; next(x) := !x;
  INVARSPEC NAME stays_false := !x
  LTLSPEC NAME switches := G F x
}

theorem toggle_switches : toggle.Satisfies (toggle.spec "switches") := by mc_hammer
theorem toggle_moves : toggle.Violates (toggle.spec "stays_false") := by mc_hammer
```

`Correct` and `Incorrect` are about all specifications at once, and `load_smv "file.smv"` reads a program from a file. [`SmvDemo.lean`](SmvDemo.lean) verifies Peterson's mutual exclusion protocol.

### Lean machines

A machine has an initial state and a function from a state and an input to the next state:

```lean
import MCHammer.ModelCheck
open MCHammer Machine.Ltl

/-- Counts to 4 and starts over; the input pauses it. -/
def counter : Machine (BitVec 3) Bool :=
  ⟨0, fun count pause => if pause then count else if count = 4 then 0 else count + 1⟩

theorem bounded : counter.Always fun count _ => count ≤ 4 := by mc_hammer
theorem reaches_four : counter.Reaches fun count _ => count = 4 := by mc_hammer
theorem can_get_stuck : counter.Violates (always (eventually (atom fun count _ => count = 0))) := by
  mc_hammer
```

`Satisfies` states that an LTL formula holds. [`MachineDemo.lean`](MachineDemo.lean) models a pedestrian crossing.

### Command line

The same checks run outside Lean, without producing a theorem:

```sh
lake exe mc-hammer examples/aiger/arbiter.aag
lake exe mc-hammer --each examples/smv/mutex_starve.smv  # each specification separately
```

The [reference](docs/reference.md) describes all goals and options, and how to use facts proved in Lean, verify a system component by component, and handle unbounded integers.

## What you can rely on

A theorem proved by `mc_hammer` does not depend on rIC3, the SAT solver, or the parsers being correct. It depends on:

- Lean itself, including its compiler, because the larger checks run as compiled code (as with `native_decide`),
- the definitions of the properties, in [`Aiger/Semantics.lean`](MCHammer/Aiger/Semantics.lean), [`Smv/Semantics.lean`](MCHammer/Smv/Semantics.lean), and [`Machine/Semantics.lean`](MCHammer/Machine/Semantics.lean).

[Assurance](docs/assurance.md) explains why.

## Examples

| File in `examples/` | Shows |
| --- | --- |
| `smv/crossing.lean` | Railway crossing: `G a → G b` proved and refuted |
| `smv/channel.lean` | Alternating bit protocol: liveness under fairness premises |
| `smv/scheduler.lean` | Round-robin scheduler: specifications proved one by one |
| `smv/multiply.lean` | Multipliers: facts proved in Lean |
| `smv/handshake.lean` | Client and server: an invariant proved in Lean |
| `smv/compose.lean` | Arbiter and clients: composition |
| `smv/accounts.lean` | Bank transfers: unbounded integers |
| `machine/lockstep.lean` | Two multipliers in lockstep: a fact proved in Lean |
| `machine/thermostat.lean` | Thermostat: `Int` and `Nat` fields |
| `machine/tank.lean` | Tank and valve: composition |
| `machine/fifo.lean`, `machine/regfile.lean`, `machine/arbiter.lean` | Hardware with adjustable sizes |

## Develop

```sh
python3 test.py          # everything: build, demos, examples, and test suites
python3 test.py --list   # list the checks
python3 test.py ltl      # run one of them
```

| Source | Contents |
| --- | --- |
| `MCHammer/ModelCheck.lean`, `MCHammer/ModelCheck/` | Tactics, and running rIC3 |
| `MCHammer/Smv/` | SMV: semantics, parser, translation to AIGER |
| `MCHammer/Machine/` | Lean machines: semantics, translation to circuits |
| Other directories and files in `MCHammer/` | AIGER, and checking certificates and counterexamples |
| `Main.lean` | Command line |
| `MCHammer/Tests/` | Unit tests |

## Credits and license

Developed by Jasper Laumen, Emily Yu, and Nils Froleyks.

`mc-hammer` is licensed under the [Apache License 2.0](LICENSE). [rIC3-mc-hammer](https://github.com/JLaumen/rIC3-mc-hammer) is distributed under the BSD 3-Clause License, and CaDiCaL under the MIT License.
