module

public import MCHammer.Smv.Syntax
public import MCHammer.Smv.Semantics
public import MCHammer.Smv.Shared
public import MCHammer.Smv.Packed
public import MCHammer.Smv.Simplify
public import MCHammer.Smv.Tableau
public import MCHammer.Smv.Bits
public import MCHammer.Smv.Reduce
public import MCHammer.Smv.Translate
public import MCHammer.Smv.Means
public import MCHammer.Smv.Correct
public import MCHammer.Smv.Compose
public import MCHammer.Smv.Bound
public import MCHammer.Smv.Infer
public import MCHammer.Smv.Safety
public import MCHammer.Smv.Witness
public import MCHammer.Smv.Print
public import MCHammer.Smv.Parser
public import MCHammer.Smv.Flatten
public import MCHammer.Smv.Elaborate

/-!
# SMV programs

* `Syntax`, `Semantics`: programs and their meaning, the specification.
* `Shared`: walks over expressions that visit each shared subexpression once; the names of a
  program, on which alone values depend.
* `Packed`: the node tables that `load_smv` writes into its term, and `decode`.
* `Simplify`: substitution and constant folding.
* `Tableau`: LTL in negation normal form and its symbolic tableau.
* `Bits`: expressions on an `Aig`, over the arithmetic of `Aig/Arith`.
* `Reduce`: assignments as constraints and the reductions before the translation, which keep
  correctness.
* `Translate`: `toAiger`, the circuit of a program.
* `Means`: the meaning of the circuit's literals.
* `Correct`: a safe and live circuit makes its program correct.
* `Compose`: specifications and facts proved apart; a component in place of a program's
  assumptions.
* `Bound`: bounds of unbounded integers that cover every path; `Infer`: their inference
  (untrusted).
* `Safety`: LTL specifications `G a → G b` as invariants, with monitors.
* `Witness`: the compiled checks of counterexamples, which prove `Violates`.
* `Print`: programs and traces in NuSMV's syntax, for messages.
* `Parser`, `Flatten`, `Elaborate`: the untrusted reader of SMV files: lexing and parsing, module
  instances, then names, types, and the rules of assignments.
-/
