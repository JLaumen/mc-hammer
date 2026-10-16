import MCHammer.Aiger.Packed
import Lean.Elab.Deriving.ToExpr

/-!
# Quoting circuits

Circuits are quoted in packed form (`Aiger.PackedCircuit`), so large AIGs become
a few large `Nat` literals rather than deep expressions.

`mc_hammer` needs the value of a circuit term. `evalExpr` compiles an auxiliary
definition, which waits until the theorems before it in the file are checked. A
circuit that `load_aiger` quoted can instead be read back from its term:
`Aiger.unquotePackedCircuit?` inverts the derived `ToExpr` instances on exactly
the terms they produce. Both are untrusted: the theorem is about the quoted terms, and the
checks of `mc_hammer` compile and run them.
-/

open Lean

namespace MCHammer

deriving instance ToExpr for Aiger.Packed
deriving instance ToExpr for Aiger.PackedCircuit

/-- Read back a raw literal `n`, or the numeral `OfNat.ofNat n` that quoting or
elaborating `n` gives. -/
def unquoteNat? (e : Lean.Expr) : Option Nat :=
  e.rawNatLit? <|> e.nat?

namespace Aiger.Unquote

/-- Read back a `Packed` quoted by its derived `ToExpr` instance. -/
partial def packed? (e : Lean.Expr) : Option Aiger.Packed := do
  let args := e.getAppArgs
  match e.getAppFn.constName?, args.size with
  | some ``Aiger.Packed.chunk, 2 => return .chunk (← unquoteNat? args[0]!) (← unquoteNat? args[1]!)
  | some ``Aiger.Packed.append, 2 => return .append (← packed? args[0]!) (← packed? args[1]!)
  | _, _ => none

/-- Read back a list quoted by its `ToExpr` instance. -/
partial def list? {α : Type} (elem : Lean.Expr → Option α) : Lean.Expr → Option (List α)
  | .app (.const ``List.nil _) _ => some []
  | .app (.app (.app (.const ``List.cons _) _) x) xs => return (← elem x) :: (← list? elem xs)
  | _ => none

end Aiger.Unquote

open Aiger.Unquote in
/-- Read back a packed circuit quoted by its derived `ToExpr` instance. -/
def Aiger.unquotePackedCircuit? (e : Lean.Expr) : Option Aiger.PackedCircuit := do
  guard (e.isAppOfArity ``Aiger.PackedCircuit.mk 10)
  let args := e.getAppArgs
  return {
    maxVar := ← unquoteNat? args[0]!
    width := ← unquoteNat? args[1]!
    inputs := ← packed? args[2]!
    latches := ← packed? args[3]!
    outputs := ← packed? args[4]!
    ands := ← packed? args[5]!
    bad := ← packed? args[6]!
    constraints := ← packed? args[7]!
    justice := ← list? packed? args[8]!
    fairness := ← packed? args[9]! }

end MCHammer
