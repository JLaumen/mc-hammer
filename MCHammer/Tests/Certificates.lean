import MCHammer

/-! # Certificate tests

The checker input's validation and eligibility, and the obligations of small certificates against
CaDiCaL: exactly the obligations that a certificate violates are satisfiable. -/

namespace MCHammer.Tests.Certificates

open Aiger Obligations

private def require (condition : Bool) (message : String) : IO Unit :=
  unless condition do throw (IO.userError message)

/-- Latches `l₁`, `l₂` (variables 2, 3) reset to 0 that input `x` (variable 1) sets for good:
`next = ¬(¬x ∧ ¬l)` through gates 4 and 5. Gate 8 is `¬(l₁ ≠ l₂)` through gates 6 and 7, so
`17` is the literal of `l₁ ≠ l₂`, never true. -/
private def twins (bad : Array Lit) : Circuit :=
  { maxVar := 8, inputs := #[2],
    latches := #[{ current := 4, next := 9, reset := 0 }, { current := 6, next := 11, reset := 0 }],
    ands := #[{ lhs := 8, rhs0 := 5, rhs1 := 3 }, { lhs := 10, rhs0 := 7, rhs1 := 3 },
      { lhs := 12, rhs0 := 7, rhs1 := 4 }, { lhs := 14, rhs0 := 6, rhs1 := 5 },
      { lhs := 16, rhs0 := 15, rhs1 := 13 }],
    bad }

private def same (c : Circuit) : Input := { model := c, witness := c }

/-- `twins #[17]` with gate `k` or latch `k` replaced. -/
private def withGate (k : Nat) (g : AndGate) : Circuit :=
  { twins #[17] with ands := (twins #[17]).ands.set! k g }
private def withLatch (k : Nat) (l : Latch) : Circuit :=
  { twins #[17] with latches := (twins #[17]).latches.set! k l }

private def validationTests : IO Unit := do
  let ok := same (twins #[17])
  require (ok.validate matches .ok () && ok.eligible) "valid input rejected"
  let rejected : List (String × Input) := [
    ("witness not in binary order", { ok with witness := { twins #[17] with inputs := #[16] } }),
    ("gate operand not below the gate", { ok with model := withGate 0 ⟨8, 9, 3⟩ }),
    ("latch next out of range", { ok with model := withLatch 0 ⟨4, 18, 0⟩ }),
    ("liveness shapes differ", { ok with model := { twins #[17] with justice := #[#[2]] } }),
    ("shared model variable out of range", { ok with shared := some #[⟨2, 18⟩] }),
    ("model variable shared twice", { ok with shared := some #[⟨2, 4⟩, ⟨4, 5⟩] }),
    ("intervention target constant", { ok with interventions := some #[⟨2, 1⟩] }),
    ("resets not stratified", { ok with witness := withLatch 0 ⟨4, 9, 8⟩ })]
  for (name, input) in rejected do
    require (input.validate matches .error _) s!"{name}: accepted"
  let ineligible : List (String × Input) := [
    ("shared gate", { ok with shared := some #[{ witness := 8, model := 2 }] }),
    ("shared variable twice", { ok with
      shared := some #[{ witness := 2, model := 2 }, { witness := 2, model := 4 }] }),
    ("reset to an input", { ok with witness := withLatch 0 ⟨4, 9, 2⟩ })]
  for (name, input) in ineligible do
    require (input.validate matches .ok () && !input.eligible) s!"{name}: eligible"

/-- The obligations whose CNF CaDiCaL satisfies. -/
private def violated (config : SolverConfig) (input : Input) : IO (List String) := do
  let prepared ← IO.ofExcept (prepare input)
  Obligation.all.filterMapM fun o => do
    match ← solve config (prepared.cnf o) with
    | .ok proof =>
        unless LRAT.verifyCert (prepared.cnf o) proof do
          throw (IO.userError s!"{o.name}: rejected proof")
        pure none
    | .error (.satisfiable _) => pure (some o.name)
    | .error error => throw (IO.userError s!"{o.name}: {error}")

def run : IO Unit := do
  validationTests
  let config ← (← SolverConfig.resolveExecutable {} "").resolveProofOptions
  let cases : List (String × Input × List String) := [
    ("inductive", same (twins #[17]), []),
    ("not inductive", same (twins #[4]), ["step"]),
    ("unsafe reset", same (twins #[5]), ["base"]),
    ("live", same { twins #[17] with justice := #[#[17]] }, []),
    ("no rank", same { twins #[17] with justice := #[#[2]] }, ["decrease", "closure"]),
    ("signal not implied", { same { twins #[17] with justice := #[#[2]] } with
      witness := { twins #[17] with justice := #[#[17]] } }, ["liveness"])]
  for (name, input, expected) in cases do
    let found ← violated config input
    require (found == expected) s!"{name}: violated {found}, expected {expected}"
  IO.println s!"passed {cases.length} certificates and the input checks"

end MCHammer.Tests.Certificates
