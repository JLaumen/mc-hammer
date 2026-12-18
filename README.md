# mc-hammer

[![CI](https://github.com/JLaumen/mc-hammer/actions/workflows/ci.yml/badge.svg)](https://github.com/JLaumen/mc-hammer/actions/workflows/ci.yml)
[![License](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)

**Model checking inside Lean 4.** mc-hammer is a tactic that proves (or refutes) safety and liveness properties of hardware circuits, SMV programs, and state machines written in Lean. It hands the problem to the [rIC3](https://github.com/JLaumen/rIC3-mc-hammer) model checker and then re-checks rIC3's answer in Lean, so every result is a kernel-checked theorem: you do not have to trust the model checker.

```lean
def arbiter : Aiger.Circuit := by load_aiger "arbiter.aag"
theorem arbiter_ok : arbiter.IsSafe ∧ arbiter.IsLive := by mc_hammer
```

## Features

- **Three kinds of input**: AIGER circuits (`.aag`, `.aig`), SMV programs (a large subset of NuSMV, from a file or written inline), and machines defined in Lean over `BitVec`, `Bool`, `Int`, `Nat`, and structures of these.
- **Safety and liveness**: invariants, justice properties with fairness, and LTL specifications.
- **Proofs and refutations**: a property that holds becomes a theorem; one that fails becomes a theorem about a counterexample, which is replayed and checked against the model.
- **Compositional reasoning**: facts proved in Lean (invariants, assumptions, earlier `mc_hammer` results) are passed to the model checker, and components can be checked separately.
- **A command-line checker** that runs the same checks outside Lean.

## Installation

### Command line only

Each [release](https://github.com/JLaumen/mc-hammer/releases) has a prebuilt archive for Linux x86_64 with `mc-hammer`, `ric3`, and `cadical`. Unpack it and run `./mc-hammer model.aig` from anywhere; nothing else is needed.

### Lean library and tactic

Requirements:

- Lean 4.37.1 (`lean-toolchain`), installed through [elan](https://github.com/leanprover/elan). Lean ships the CaDiCaL SAT solver that mc-hammer uses.
- Rust (stable), Clang, CMake, and Make, to build rIC3. Set `CC` and `CXX` to use another C and C++ compiler.

```sh
git clone --recurse-submodules https://github.com/JLaumen/mc-hammer
cd mc-hammer
lake build
```

`lake build` builds the Lean library, the command-line tool, and the bundled rIC3 (in `rIC3/`, fetched automatically if you cloned without `--recurse-submodules`). Run Lean and `mc-hammer` from the repository root, where mc-hammer finds rIC3 (or see [Configuration](#configuration)).

## Quick start

Try the demos:

```sh
lake lean AigerDemo.lean     # circuits: IsSafe, IsLive, IsUnsafe, IsNotLive
lake lean SmvDemo.lean       # SMV: Peterson's mutual exclusion
lake lean MachineDemo.lean   # machines written in Lean
```

Use `lake lean`, not `lake env lean`: it runs the compiled tactics, which is much faster on large inputs.

## Usage

Import `MCHammer.ModelCheck` and state the property as a goal; `mc_hammer` proves it or fails with an explanation (for a false property, a counterexample).

### Circuits

```lean
import MCHammer.ModelCheck
open MCHammer

def c : Aiger.Circuit := by load_aiger "model.aag"   -- ASCII or binary AIGER
theorem safe : c.IsSafe := by mc_hammer
theorem live : c.IsLive := by mc_hammer
theorem bug  : c.IsUnsafe := by mc_hammer             -- ¬ c.IsSafe, from a counterexample
```

### SMV programs

```lean
def P : Smv.Program := by load_smv "model.smv"
def Q : Smv.Program := smv {
  MODULE main
  VAR x : boolean;
  ASSIGN init(x) := FALSE; next(x) := !x;
  INVARSPEC NAME never_set := !x
}

theorem p_correct : P.Correct := by mc_hammer                         -- every specification holds
theorem q_fails   : Q.Violates (Q.spec "never_set") := by mc_hammer   -- one specification fails
```

Goals: `Correct`, `Incorrect`, `Satisfies s`, and `Violates s`. SMV supports `INVARSPEC` and future-time `LTLSPEC`, modules, fairness, and `integer` variables (with `mc_hammer bounds`); CTL is not supported. See [Supported SMV](docs/reference.md#supported-smv).

### Lean machines

A `Machine σ ι` is a reset state and a transition function over state `σ` and input `ι`:

```lean
structure Fifo where
  head : BitVec 8
  count : BitVec 3

def m : Machine Fifo Bool := ⟨⟨0, 0⟩, fun s push => …⟩

theorem bounded : m.Always fun s _ => s.count ≤ 4 := by mc_hammer

open Machine.Ltl in
theorem drains : m.Satisfies (always (eventually (atom fun s _ => s.count = 0))) := by mc_hammer

theorem full : m.Reaches fun s _ => s.count > 3 := by mc_hammer
```

Pass definitions to unfold as `mc_hammer [f, g]`, and give intervals for `Int` and `Nat` fields as `mc_hammer bounds [("temp", 17, 24)]`.

### Facts and composition

A hypothesis in the local context is passed to the model checker, which often makes hard problems easy:

```lean
theorem stronger : m.Always fun s _ => s.count ≠ 7 := by
  have := bounded     -- proved earlier, by mc_hammer or by hand
  mc_hammer
```

Programs and machines can also be checked one component at a time (`P.compose Q`, `m.compose c om oc`). The [reference](docs/reference.md) describes every goal, option, and error.

### Command line

```sh
lake exe mc-hammer model.aig               # exit 0: safe and live; 10: counterexample; 1: no answer
lake exe mc-hammer program.smv --each      # check each specification on its own
lake exe mc-hammer model.aig witness.aig   # check an existing Certifaiger witness
lake exe mc-hammer --help
```

The command line runs the same checks as the tactic but does not produce a kernel proof.

## Examples

`examples/` has small systems, one per file (`lake lean examples/smv/crossing.lean`):

| Example | System | Shows |
|---|---|---|
| `aiger/*.aag` | dining philosophers, a two-client arbiter | the circuits of `AigerDemo.lean`, safe, live, and buggy |
| `smv/crossing.lean` | a railway crossing | `G a → G b` proved, and refuted by a lasso |
| `smv/channel.lean` | the alternating bit protocol | fairness premises `G F p ∧ … → φ` |
| `smv/scheduler.lean` | a round-robin scheduler | specifications proved separately, `G F c` as fairness |
| `smv/multiply.lean` | two multiplier pipelines | facts proved in Lean |
| `smv/handshake.lean` | a client and a multiplier server | an invariant proved in Lean that speeds up rIC3 |
| `smv/compose.lean` | an arbiter and two clients | composition |
| `smv/accounts.lean` | transfers between two accounts | `integer` variables and bounds |
| `machine/lockstep.lean` | two multipliers in lockstep | a fact proved in Lean |
| `machine/thermostat.lean` | a thermostat | `Int` and `Nat` fields |
| `machine/tank.lean` | a tank and its valve | composition |
| `machine/fifo.lean`, `regfile.lean`, `arbiter.lean` | a FIFO, a register file, an arbiter | parameterized sizes |

## How it works

rIC3 decides the property. If it holds, rIC3 writes a [Certifaiger](https://github.com/Froleyks/certifaiger) witness circuit; mc-hammer reduces it to nine SAT problems, solves them with CaDiCaL, and checks the LRAT proofs with Lean's verified LRAT checker. If the property fails, mc-hammer replays rIC3's counterexample against the circuit, program, or machine. SMV programs and Lean machines are translated to circuits by a translation proved correct in Lean.

**Trust.** rIC3, CaDiCaL, the parsers, and the encoders are not trusted. A theorem relies only on Lean's kernel, the semantics in `MCHammer/Aiger/Semantics.lean`, `MCHammer/Smv/Semantics.lean`, and `MCHammer/Machine/Semantics.lean`, and the compiled checks, which appear as `nativeEqTrue` axioms (as with `native_decide`) in `#print axioms`.

## Configuration

mc-hammer looks for rIC3 in the environment variable `MC_HAMMER_RIC3`, then next to the executable, then at `rIC3/target/release/ric3` in the working directory, then on `PATH`.

It looks for CaDiCaL in the `sat.solver` option (`--solver` on the command line), then next to the executable or in the Lean toolchain's `bin/`, then on `PATH`.

## Documentation

- [Reference](docs/reference.md): all goals, options, results, and the supported SMV subset.
- [rIC3-mc-hammer](https://github.com/JLaumen/rIC3-mc-hammer): the model checker and its certificates.

## License

mc-hammer is licensed under the [Apache License 2.0](LICENSE). rIC3 is distributed under the BSD 3-Clause License, CaDiCaL under the MIT License.
