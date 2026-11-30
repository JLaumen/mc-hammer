import MCHammer.Smv.Packed
import MCHammer.Aiger.Quote
import Lean.Elab.Deriving.ToExpr

/-!
# Quoting programs

Programs are quoted in packed form (`Smv.PackedProgram`) by the derived `ToExpr` instances, and
`Smv.unquotePackedProgram?` inverts them on the terms they produce, without evaluating them
(`Aiger/Quote` explains why); `smv_unfold` quotes a program as a literal, for proofs about its
parts. Untrusted: the quoted terms are what the theorem is about, and the kernel checks the proof
against them.
-/

open Lean

namespace MCHammer

deriving instance ToExpr for Smv.Ty
deriving instance ToExpr for Smv.UnOp
deriving instance ToExpr for Smv.BinOp
deriving instance ToExpr for Smv.Expr
deriving instance ToExpr for Smv.Ltl
deriving instance ToExpr for Smv.Spec
deriving instance ToExpr for Smv.AssignKind
deriving instance ToExpr for Smv.Choice
deriving instance ToExpr for Smv.Assign
deriving instance ToExpr for Smv.Program
deriving instance ToExpr for Smv.PackedProgram

namespace Smv.Unquote

open Aiger.Unquote (list?)

/-- Read back a string literal. -/
def string? : Lean.Expr → Option String
  | .lit (.strVal s) => some s
  | _ => none

/-- Read back a pair, its components by `first` and `second`. -/
def pair? {α β : Type} (first : Lean.Expr → Option α) (second : Lean.Expr → Option β)
    (e : Lean.Expr) : Option (α × β) := do
  guard (e.isAppOfArity ``Prod.mk 4)
  return (← first (e.getArg! 2), ← second (e.getArg! 3))

/-- Read back a `Smv.Spec`, quoted or elaborated from a numeral. -/
def spec? (e : Lean.Expr) : Option Smv.Spec := do
  let args := e.getAppArgs
  match e.getAppFn.constName?, args.size with
  | some ``Smv.Spec.invar, 1 => return .invar (← unquoteNat? args[0]!)
  | some ``Smv.Spec.ltl, 1 => return .ltl (← unquoteNat? args[0]!)
  | _, _ => none

/-- Read back a `Smv.Ty`. -/
def ty? (e : Lean.Expr) : Option Smv.Ty := do
  let args := e.getAppArgs
  match e.getAppFn.constName?, args.size with
  | some ``Smv.Ty.bool, 0 => return .bool
  | some ``Smv.Ty.range, 2 => return .range (← args[0]!.int?) (← args[1]!.int?)
  | some ``Smv.Ty.enum, 1 => return .enum (← list? Lean.Expr.int? args[0]!)
  | some ``Smv.Ty.integer, 0 => return .integer
  | _, _ => none

end Smv.Unquote

open Smv.Unquote Aiger.Unquote in
/-- Read back a packed program quoted by its derived `ToExpr` instance. -/
def Smv.unquotePackedProgram? (e : Lean.Expr) : Option Smv.PackedProgram := do
  guard (e.isAppOfArity ``Smv.PackedProgram.mk 17)
  let a := e.getAppArgs
  let decls := list? (pair? unquoteNat? ty?)
  return {
    vars := ← decls a[0]!, ivars := ← decls a[1]!, width := ← unquoteNat? a[2]!
    exprs := ← packed? a[3]!, members := ← packed? a[4]!, choices := ← packed? a[5]!
    ltls := ← packed? a[6]!, assigns := ← packed? a[7]!, init := ← packed? a[8]!
    invar := ← packed? a[9]!, trans := ← packed? a[10]!, fairness := ← packed? a[11]!
    invarSpecs := ← packed? a[12]!, ltlSpecs := ← packed? a[13]!
    specNames := ← list? (pair? string? spec?) a[14]!
    symbols := ← list? (pair? string? Lean.Expr.int?) a[15]!
    idents := ← list? string? a[16]! }

end MCHammer
