module

public import MCHammer.Machine.Semantics
public import MCHammer.Machine.Packable
public import MCHammer.Machine.Term
public import MCHammer.Machine.Blast
public import MCHammer.Machine.Circuit
public import MCHammer.Machine.Transfer
public import MCHammer.Machine.Refute
public import MCHammer.Machine.Ltl
public import MCHammer.Machine.Compose

/-!
# Lean machines

* `Semantics`: deterministic machines written in Lean and their safety and LTL properties, the
  specification.
* `Packable`: bit-level representations of a machine's state and input types.
* `Term`: reflected terms over the packed state and input, and reflected machines (`Netlist`).
* `Blast`: the gates of a reflected term, and their meaning.
* `Circuit`: the circuit of a reflected machine, safe only if the machine obeys its property.
* `Transfer`: from a reflected machine back to the Lean machine.
* `Refute`: counterexamples checked against the Lean machine.
* `Ltl`: LTL properties through the tableau circuit.
* `Compose`: a machine with a component, proved in parts.
-/
