import MCHammer.Counterexample.Check
import Lean.Elab.Deriving.ToExpr

/-!
# Quoting trace columns

The bit columns of a replayed counterexample, quoted for the compiled check that runs on them.
Untrusted: the check runs on the quoted term.
-/

open Lean

namespace MCHammer

deriving instance ToExpr for Aiger.Counterexample.Columns

end MCHammer
