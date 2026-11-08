module

@[expose] public section

/-!
# SMV programs

The fragment of SMV that mc-hammer model checks (`Program`), part of the specification
(`Smv/Semantics`): a single module with typed variables, `ASSIGN` declarations, `INIT`, `INVAR`,
and `TRANS` constraints, fairness conditions, invariant specifications, and LTL specifications with
future operators. A program declares state and input variables of Boolean, bounded integer, and
enumerated types, and of NuSMV's unbounded `integer` type. The reader expands `DEFINE`s as macros.

Every value is an integer. `FALSE` and `TRUE` are `0` and `1`, and a symbolic constant of an
enumerated type is an integer that the reader chooses; `Program.symbols` records the names of the
constants. Like the identifiers of names (`Program.idents`) and the names of specifications, they
serve messages only and do not affect the meaning of a program.
-/

namespace MCHammer
namespace Smv

/-- A name: the index of its identifier in `Program.idents`. Names are numbers
so that the kernel compares them cheaply. -/
abbrev Name := Nat

/-- The type of a declared name. -/
inductive Ty where
  | bool
  /-- The integers from `lo` to `hi`. -/
  | range (lo hi : Int)
  /-- The listed values: symbolic constants or integers. -/
  | enum (values : List Int)
  /-- Every integer. -/
  | integer
  deriving DecidableEq

/-- The unary operators: Boolean negation and arithmetic negation. -/
inductive UnOp where
  | not
  | neg
  deriving Repr, DecidableEq, Inhabited, Hashable

/-- The binary operators. `div` rounds toward zero, and `mod` is its
remainder, with the sign of the dividend. -/
inductive BinOp where
  | and
  | or
  | xor
  | implies
  | iff
  | eq
  | lt
  | le
  | add
  | sub
  | mul
  | div
  | mod
  deriving Repr, DecidableEq, Inhabited, Hashable

/-- An expression. `next x` reads `x` in the successor state. Boolean
operators read every nonzero value as true and return `0` or `1`. -/
inductive Expr where
  | const (value : Int)
  | var (name : Name)
  | next (name : Name)
  | un (op : UnOp) (arg : Expr)
  | bin (op : BinOp) (left right : Expr)
  | ite (cond thenExpr elseExpr : Expr)
  deriving Repr, DecidableEq, Inhabited

/-- An LTL formula over expressions of the current state. -/
inductive Ltl where
  | atom (expr : Expr)
  | not (arg : Ltl)
  | and (left right : Ltl)
  | or (left right : Ltl)
  | implies (left right : Ltl)
  | iff (left right : Ltl)
  | next (arg : Ltl)
  | eventually (arg : Ltl)
  | always (arg : Ltl)
  | «until» (left right : Ltl)
  | release (left right : Ltl)
  deriving DecidableEq, Inhabited

/-- A specification of a program: its `i`-th invariant or LTL
specification, counted from 0. -/
inductive Spec where
  | invar (i : Nat)
  | ltl (i : Nat)
  deriving DecidableEq

/-- The three forms of `ASSIGN`: `init(x) := …`, `next(x) := …`, and `x := …`. -/
inductive AssignKind where
  | init
  | next
  | invar
  deriving DecidableEq

/-- The right side of an assignment: an expression, a set of choices
`{e₁, …, eₙ}`, or a case split over such right sides. The empty set is the
value of a `case` without a matching condition. -/
inductive Choice where
  | expr (e : Expr)
  | set (choices : List Expr)
  | ite (cond : Expr) (thenChoice elseChoice : Choice)
  deriving DecidableEq, Inhabited

/-- An assignment of a value of `rhs` to `var`. -/
structure Assign where
  kind : AssignKind
  var : Name
  rhs : Choice
  deriving DecidableEq

/-- A flattened SMV `main` module with its specifications. `vars` and `ivars`
declare the names with their types. `idents` records the identifier of every
name, `specNames` the `NAME`s of specifications, and `symbols` the
identifiers of symbolic constants with their values; none of them affects
the meaning of the program. -/
structure Program where
  vars : List (Name × Ty) := []
  ivars : List (Name × Ty) := []
  assigns : List Assign := []
  init : List Expr := []
  invar : List Expr := []
  trans : List Expr := []
  fairness : List Expr := []
  invarSpecs : List Expr := []
  ltlSpecs : List Ltl := []
  specNames : List (String × Spec) := []
  symbols : List (String × Int) := []
  idents : List String := []
  deriving DecidableEq

end Smv
end MCHammer
