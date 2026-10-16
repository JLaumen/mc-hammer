# Assurance

What an mc-hammer theorem rests on. `README.md` summarizes it.

## Specifications and untrusted parts

- Circuits: `MCHammer/Aiger/Semantics.lean` (`IsSafe`, `IsLive`, `IsUnsafe`, `IsNotLive`), from the AND equations, constraints, resets, latch updates, and safety, fairness, and justice literals.

rIC3, CaDiCaL, the AIGER and trace parsers, the packing encoders, the readers of quoted terms, and the messages and traces shown to the user are untrusted.

## SAFE

1. `Checker.prepare` validates model and witness (`Input.validate`, which requires binary AIGER order), builds the nine obligations as roots of one `Aig` (`Obligations.prepare`), and decides `Input.eligible`. The `Aig`'s `table` is a hint that `Aig.mkAnd` checks. `construct_means`: in every valuation sound for the gates (`Aig.Sound`, to which `Aig.extend_sound` extends every valuation of the atoms, given the checked `Aig.ordered`), each root has the value of its obligation (`holds`) over the literal values of the circuit copies (`copy_means`, `roots_means`).
2. Every obligation needs an LRAT refutation of its CNF that Lean's LRAT checker accepts (`Checker.verifyAll`). The CNF encoding (`Cnf`: ITEs, conjunction runs, per-root cone of influence, Plaisted–Greenbaum, dense numbering with a checked inverse) is proved sound: every clause holds in every valuation sound for the gates that falsifies the root (`Cnf.eval_of_encode_unsat`), so a refuted CNF makes its obligation `Prepared.Valid`.
3. `LRAT.verifyCert` accepts a CNF containing the empty clause without a proof (proved sound), and checks other proofs against the CNF as CaDiCaL receives it. Proof serialization (`LRAT.encode`, `decode`, `Binary.read`) is untrusted: a fault only rejects.
4. `Obligations.isSafe_and_isLive`: valid obligations of an eligible input make the model safe and live, by reasoning on circuit states (`holds_of_valid`). `base` and `step` make the witness inductive, `decrease`, `closure`, and `consistent` a ranked witness for the liveness signals it reads on its edges, and `reset`, `transition`, `property`, and `liveness` make it simulate the model; the finite state space does the rest. `Checker.Verified.isSafe_and_isLive` composes the steps.

`mc_hammer` proves `Checker.checkProofs input proofs = true` (preparation, then `verifyAll`) as a compiled check (below), and `Checker.isSafe_and_isLive_of_checkProofs` builds `Checker.Verified` from it. The compiled checks, with the counterexample checks (below), are the only axioms beyond `propext`, `Classical.choice`, and `Quot.sound`: the source has no `sorry`, `axiom`, or `native_decide`. The kernel would have to evaluate the whole AIG construction, CNF encoding, and LRAT checking to replace them. `input` is `PackedInput.decode model p`, for the goal's model, or its `safetyPart` or `livenessPart`; `prepare` also runs before the check, on the same value, only to give CaDiCaL its CNFs.

## Counterexamples

A circuit's trace is replayed into bit columns (`Counterexample.Columns`), untrusted data. `checkUnsafe` and `checkLasso` check reset, gates, constraints, transitions, and the violated bad literal, or a lasso whose loop meets every fairness literal and the selected justice group; `checkUnsafe_spec` and `checkLasso_spec` give `IsUnsafe` and `IsNotLive`. `mc_hammer` proves `checkUnsafe c len columns index = true` (or `checkLasso …`) as a compiled check.

## Compiled checks

Each compiled check is an axiom `check = true` (`…._native.mc_hammer.ax…`) of Lean's `nativeEqTrue` (`nativeCheck`), the machinery of `native_decide`: it compiles the closed term `check` and runs it, so it trusts Lean's kernel, compiler, and runtime, and `nativeEqTrue`, and nothing of mc-hammer's: the values that `mc_hammer` computes to run rIC3 and CaDiCaL, through the readers of quoted terms (`Aiger.unquotePackedCircuit?`), and the quotations of certificates and traces are untrusted, since the check runs on what its term denotes. `load_aiger` definitions are compiled, so that the checks can run them. `nativeCheck` runs `nativeEqTrue` in a thread of its own; like `native_decide`, it waits until the earlier declarations of the file are checked.

## Split and vacuous goals

rIC3 decides the bad and justice properties of a circuit in one run and reports a violation of any of them. `mc_hammer` decides `IsSafe ∧ IsLive` on the whole circuit, but `IsSafe` or `IsLive` alone, and a conjunction of a circuit with one kind of property, on `safetyPart` or `livenessPart`; `isSafe_of_safetyPart` and `isLive_of_livenessPart` carry the result back, and counterexamples are checked against the circuit itself. A circuit without safety (justice) properties is safe (live) by `isSafe_of_safetyProperties_isEmpty` (`isLive_of_justice_isEmpty`), emptiness by `decide`.

## Outside the proofs and limits

The parsers are not proved to match the AIGER format, nor compiled binaries their sources; platform and file-system behavior are assumed. Validation requires binary AIGER order, into which the reader puts ASCII files. Eligibility requires shared witness sources to be distinct inputs or latches and witness resets `0`, `1`, or the latch itself; other Certifaiger certificates pass only `--unsafe`. A circuit with fairness constraints but no justice property is rejected, since rIC3 would ignore them. rIC3's `portfolio` engine handles bad properties alone or one justice property alone (with `general` among its liveness workers), `general` every other mix; both are untrusted.

