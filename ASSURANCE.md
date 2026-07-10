# Assurance

What an accepted certificate rests on. `README.md` summarizes it.

## Specifications and untrusted parts

- Circuits: `MCHammer/Aiger/Semantics.lean` (`IsSafe`, `IsLive`), from the AND equations, constraints, resets, latch updates, and safety, fairness, and justice literals.

CaDiCaL, the AIGER parser, and the messages shown to the user are untrusted.

## SAFE

1. `Checker.prepare` validates model and witness (`Input.validate`, which requires binary AIGER order), builds the nine obligations as roots of one `Aig` (`Obligations.prepare`), and decides `Input.eligible`. The `Aig`'s `table` is a hint that `Aig.mkAnd` checks. `construct_means`: in every valuation sound for the gates (`Aig.Sound`, to which `Aig.extend_sound` extends every valuation of the atoms, given the checked `Aig.ordered`), each root has the value of its obligation (`holds`) over the literal values of the circuit copies (`copy_means`, `roots_means`).
2. Every obligation needs an LRAT refutation of its CNF that Lean's LRAT checker accepts (`Checker.verifyAll`). The CNF encoding (`Cnf`: ITEs, conjunction runs, per-root cone of influence, Plaisted–Greenbaum, dense numbering with a checked inverse) is proved sound: every clause holds in every valuation sound for the gates that falsifies the root (`Cnf.eval_of_encode_unsat`), so a refuted CNF makes its obligation `Prepared.Valid`.
3. `LRAT.verifyCert` accepts a CNF containing the empty clause without a proof (proved sound), and checks other proofs against the CNF as CaDiCaL receives it. Proof serialization (`LRAT.encode`, `decode`, `Binary.read`) is untrusted: a fault only rejects.
4. `Obligations.isSafe_and_isLive`: valid obligations of an eligible input make the model safe and live, by reasoning on circuit states (`holds_of_valid`). `base` and `step` make the witness inductive, `decrease`, `closure`, and `consistent` a ranked witness for the liveness signals it reads on its edges, and `reset`, `transition`, `property`, and `liveness` make it simulate the model; the finite state space does the rest. `Checker.Verified.isSafe_and_isLive` composes the steps. The CLI accepts a certificate only with `Checker.Verified`, computed by Lean's compiled code: it trusts Lean's compiler and runtime, and the source has no `sorry` or `axiom`.

## Outside the proofs and limits

The parsers are not proved to match the AIGER format, nor compiled binaries their sources; platform and file-system behavior are assumed. Validation requires binary AIGER order, into which the reader puts ASCII files. Eligibility requires shared witness sources to be distinct inputs or latches and witness resets `0`, `1`, or the latch itself; other Certifaiger certificates pass only `--unsafe`.

