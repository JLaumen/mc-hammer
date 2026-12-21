# Assurance

What a theorem proved by `mc_hammer` relies on, and why accepting an answer is sound. You do not need this page to use mc-hammer; see the [reference](reference.md) for that.

1. rIC3 searches for an answer. SMV programs and Lean machines are first translated to AIGER circuits.
2. If the property holds, rIC3 writes a [Certifaiger](https://github.com/Froleyks/certifaiger) witness circuit. mc-hammer turns its validity into nine SAT problems, CaDiCaL solves them with LRAT proofs, and Lean's verified LRAT checker (that of `bv_decide`) checks these proofs.
3. If the property is violated, rIC3 writes a trace. mc-hammer checks it against the circuit, the SMV program, or the Lean machine.

## What is trusted

- Lean's kernel, compiler, and runtime.
- The definitions of the properties:
  - **Circuits**: `MCHammer/Aiger/Semantics.lean` (`IsSafe`, `IsLive`, `IsUnsafe`, `IsNotLive`).
  - **SMV programs**: `MCHammer/Smv/Semantics.lean` (`InvariantsHold`, `LtlHolds`, `Correct`, `Satisfies`, `Violates`).
  - **Lean machines**: `MCHammer/Machine/Semantics.lean` (`Run`, `Always`, `AlwaysUnder`, `Satisfies`, `Reaches`, `Violates`).

A theorem about a loaded file is about the circuit or program that the parser produced. The parser is not verified, so whether that matches the file is for you to judge.

## What is not trusted

rIC3, CaDiCaL, the parsers for AIGER, SMV, and traces, the packing encoders, the readers of quoted terms, the inference of bounds (`MCHammer/Smv/Infer.lean`), and error messages. A mistake in one of these can make `mc_hammer` fail, but not prove a false theorem.

## Axioms

`#print axioms` shows at most:

- `propext`, `Classical.choice`, and `Quot.sound`, the standard axioms of Lean, and
- axioms named `…._native.mc_hammer.ax…`, one for each check that runs as compiled code.

The kernel would be too slow for the large checks on circuits, CNFs, and LRAT proofs. `mc_hammer` runs them through Lean's `nativeEqTrue` (`nativeCheck`), the mechanism behind `native_decide`. These are `Checker.checkProofs`, the counterexample checks for circuits and SMV programs, `Program.allTrue`, and the checks on the restriction to bounds. Each of them runs on the circuit or program that the theorem is about.

Counterexamples for Lean machines are evaluated by the kernel and add no such axiom. The source contains no `sorry`, `axiom`, or `native_decide`.

## Certificates

1. `Checker.prepare` validates the model and the witness (`Input.validate`), builds the nine Certifaiger obligations in one hashed AND-inverter graph (`Obligations.prepare`), and checks `Input.eligible`. Hash-table lookups are only hints, which `Aig.mkAnd` verifies. `construct_means` proves that the root of each obligation represents its condition, for every valuation that respects the gates.
2. Each obligation is encoded as a CNF (`Cnf`). The encoding recognizes ITE, XOR, and conjunctions, keeps only the gates that a root depends on, uses Plaisted–Greenbaum polarity, and numbers variables densely with a checked inverse. `Cnf.eval_of_encode_unsat` proves that the obligation holds if the CNF is unsatisfiable (`Prepared.Valid`).
3. `LRAT.verifyCert` checks each LRAT proof against exactly the CNF that the solver received. A CNF that contains the empty clause is accepted directly, which is proved sound. Writing and trimming proofs is not trusted: a damaged proof is rejected.
4. `Obligations.isSafe_and_isLive` and `Checker.Verified.isSafe_and_isLive` conclude `IsSafe ∧ IsLive` from the nine obligations, over the finite state space: the inductive invariant (`base`, `step`), the ranking for liveness (`decrease`, `closure`, `consistent`), and the simulation of the model by the witness (`reset`, `transition`, `property`, `liveness`).

## Counterexamples

- **Circuits**: `checkUnsafe` or `checkLasso` checks the replayed trace (`Counterexample.Columns`). `checkUnsafe_spec` and `checkLasso_spec` prove that acceptance implies `IsUnsafe` or `IsNotLive`.
- **SMV programs**: `refutesInvar` or `refutesLtl` checks the trace directly against the semantics of the program. This includes lassos for `G a → G b`, which are joined from two rIC3 runs.
- **Lean machines**: the kernel evaluates the run (`MCHammer/Machine/Refute.lean`).

## Translation of SMV programs

`Smv.toAiger P` lowers the assignments (`P.lower`), simplifies the program (`P.reduced`), and translates constraints and LTL formulas (`Smv/Tableau`) to a circuit. The simplifications lift invariants, prune the program, and recode values with a checked permutation. `Smv.Program.correct_of_isSafe_and_isLive` proves that the program is correct if the circuit is safe and live, using only the standard axioms.

- **Faster implementations** (`*Fast`) replace the specified functions through `@[csimp]`, which requires a proof that they are equal. Memoization by pointer (`ExprKey`, `withPtrEqDecEq`) is logically the identity.
- **Special forms of LTL** are checked as simpler programs: `G a → G b` as `P.safety`, and `G F p ∧ … → φ` as `P.fair`. `correct_of_safety` and `correct_of_fair` prove this sound.
