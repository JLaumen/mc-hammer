module

public import MCHammer.Obligations.Input
public import MCHammer.Obligations.Build
public import MCHammer.Obligations.Soundness

/-!
# Certificate obligations

* `Input`: the checker input, its metadata, validation, and eligibility.
* `Build`: the nine obligations as roots of one `Aig`, their value lemmas, and their CNFs.
* `Soundness`: valid obligations of an eligible input make the model safe and live.
-/
