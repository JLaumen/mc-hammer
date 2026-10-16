import MCHammer.Obligations.Input
import MCHammer.Aiger.Quote
import Lean.Elab.Deriving.ToExpr

/-!
# Quoting checker inputs

A certificate's checker input as a term (`quoteInput`): its packed form completed with the goal's
model. Untrusted: the compiled check runs on the quoted term.
-/

open Lean

namespace MCHammer

deriving instance ToExpr for Obligations.PackedInput

/-- `PackedInput.decode modelExpr packed`, the input that `packed` completes with the model that
`modelExpr` denotes. -/
def quoteInput (modelExpr : Expr) (packed : Obligations.PackedInput) : Expr :=
  mkApp2 (mkConst ``Obligations.PackedInput.decode) modelExpr (toExpr packed)

end MCHammer
