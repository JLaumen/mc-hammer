module

public import MCHammer.Counterexample.Parser
public import MCHammer.Counterexample.Replay
public import MCHammer.Counterexample.Check

/-!
# AIGER counterexamples

* `Parser`: witness traces in the AIGER 1.9 format.
* `Replay`: a trace simulated on the circuit, as bit columns.
* `Check`: the compiled checks of the columns, which prove `IsUnsafe` or `IsNotLive`.
-/
