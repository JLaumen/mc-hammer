import MCHammer.Smv.Elaborate
import MCHammer.Smv.Quote

/-! # SMV reader tests

Operator precedence and associativity, module instances, and `next` in LTL (equal programs for
equal readings), accepted programs, and rejected ones with the reason in the message; the packed
form of the accepted programs and the examples decodes to the program and reads back from its
quotation. -/

namespace MCHammer.Tests.SmvReader

private def require (condition : Bool) (message : String) : IO Unit :=
  unless condition do throw (IO.userError message)

private def header : String :=
  "MODULE main\nVAR x : 0..7; b : boolean; s : {a, c};\nIVAR i : boolean;\n"

private def parse (body : String) : Except String Smv.Program :=
  Smv.parseProgramBytes (header ++ body).toUTF8

/-- `INVARSPEC` formulas that must read as the same program. -/
private def sameReadings : List (String × String) := [
  ("x != 3", "!(x = 3)"), ("x > 3", "3 < x"), ("x >= 3", "3 <= x"),
  ("b -> b -> b", "b -> (b -> b)"), ("b | b & b", "b | (b & b)"),
  ("b <-> b -> b", "(b <-> b) -> b"),
  ("x + 1 * 2 - 3 < 4", "((x + (1 * 2)) - 3) < 4"), ("x - 1 - 1 < 4", "((x - 1) - 1) < 4"),
  ("b xor b | b", "(b xor b) | b"), ("b xnor b", "b <-> b"),
  ("x in {1, 2} union {3}", "x in ({1, 2} union {3})"),
  ("b ? b : b ? b : b", "b ? b : (b ? b : b)"),
  ("abs(x) < max(x, 2)", "(x < 0 ? -x : x) < (x < 2 ? 2 : x)"), ("x mod 2 = 1", "(x mod 2) = 1")]

/-- Bodies that must read as the same program: module instances and `next` in LTL. -/
private def sameBodies : List (String × String) := [
  ("VAR m : M(b);\nMODULE M(p)\nVAR y : boolean;\nASSIGN next(y) := p;\nINVARSPEC y -> p",
    "VAR m.y : boolean;\nASSIGN next(m.y) := b;\nINVARSPEC m.y -> b"),
  ("LTLSPEC b -> next(x) = 1", "LTLSPEC b -> X (x = 1)")]

/-- Bodies that must be accepted. -/
private def accepted : List String := [
  "ASSIGN init(x) := 0; next(x) := case b : x + 1; TRUE : x; esac;\nINVARSPEC x >= 0",
  "ASSIGN next(x) := {1, 2, 3};", "ASSIGN next(x) := case b : 1..3; TRUE : x; esac;",
  "DEFINE d := x + 1; e := d * 2;\nINVARSPEC e < 100", "INVARSPEC NAME p := b\nINVARSPEC b",
  "LTLSPEC G (b -> F !b) & X b U b | b V b", "LTLSPEC NAME q := G F b",
  "INVARSPEC s = a | x = +3 | x = -3",
  "-- comment\nINVARSPEC b /-- block --/", "TRANS i & next(x) = 1\nFAIRNESS b\nJUSTICE !b",
  "CONSTANTS e, f;\nDEFINE d := e;\nINVARSPEC b", "DEFINE d := {1, 2}; e := case b : 1..3; esac;",
  "VAR z : integer;\nIVAR j : integer;\nASSIGN next(z) := z + j;\nINVARSPEC z >= 0"]

/-- Bodies that must be rejected, with a part of the message. -/
private def rejected : List (String × String) := [
  ("INVARSPEC zz", "undeclared"), ("INVARSPEC x", "expected a boolean"), ("INVARSPEC x = b", ""),
  ("INVARSPEC b + 1 = 2", "expected an integer"), ("INVARSPEC s + 1 = 2", ""),
  ("INVARSPEC abs(x, 1) < 2", "abs takes one argument"),
  ("INVARSPEC max(x) < 2", "max takes two arguments"),
  ("INVARSPEC x < 2147483648", "illegal integer"), ("INVARSPEC x < 2 @ 3", "unexpected character"),
  ("INVARSPEC x < (2", "expected ')'"), ("INVARSPEC x <", "expected an expression"),
  ("INVARSPEC b; extra", "unsupported section"), ("/-- not closed\nINVARSPEC b", "not closed"),
  ("INVARSPEC x in 3..1", "empty range"), ("VAR r : 3..1;", ""),
  ("VAR x : boolean;", "declared twice"),
  ("VAR case : boolean;", ""), ("DEFINE d := e; e := d;\nINVARSPEC d", "circular"),
  ("DEFINE d := x + b;", "DEFINE d"), ("DEFINE d := zz;", "undeclared"),
  ("DEFINE d := next(i);", "DEFINE d: next cannot apply to the input"),
  ("LTLSPEC G next(i)", "next cannot apply to the input"),
  ("ASSIGN x := 1; x := 2;", "multiple assignment"), ("ASSIGN x := x + 1;", "recursively defined"),
  ("ASSIGN i := TRUE;", "input"), ("INIT i", "input"), ("TRANS next(next(x)) = 1", "nested"),
  ("INVARSPEC next(x) = 1", "next"), ("LTLSPEC Y b", "past-time"), ("LTLSPEC b S b", "past-time"),
  ("INVARSPEC F b", "only allowed in LTLSPEC"),
  ("LTLSPEC (F b) + 1 = 2", "expected a boolean"), ("LTLSPEC b ? F b : b", "temporal"),
  ("LTLSPEC NAME q := G b\nINVARSPEC NAME q := b", "same NAME"), ("VAR t : {a, 1};", ""),
  ("VAR a : array 0..2 of boolean;", "arrays"),
  ("VAR m : M;", "undeclared module"), ("VAR m : M(b);\nMODULE M(p, q)", "takes 2"),
  ("VAR m : M;\nMODULE M\nVAR n : M;", "without end"),
  ("LTLSPEC next(x) = x", "both the current and the next"), ("SPEC AG b", "CTL"),
  ("CTLSPEC AF b", "CTL"), ("LTLSPEC EF b", "CTL"), ("INVARSPEC AG b", "CTL")]

/-- The packing of `P` reads back from its quotation and decodes to `P`. -/
private def roundTrip (P : Smv.Program) : Bool :=
  let p := Smv.PackedProgram.encode P
  Smv.unquotePackedProgram? (Lean.toExpr p) == some p && p.decode == P

def run : IO Unit := do
  let spec (e : String) := s!"INVARSPEC {e}"
  for (left, right) in sameReadings.map (fun (l, r) => (spec l, spec r)) ++ sameBodies do
    match parse left, parse right with
    | .ok l, .ok r => require (l == r) s!"'{left}' and '{right}' read differently"
    | .error message, _ | _, .error message =>
      throw (IO.userError s!"'{left}' / '{right}': {message}")
  for body in accepted do
    match parse body with
    | .ok P => require (roundTrip P) s!"{body}: the packed program decodes differently"
    | .error message => throw (IO.userError s!"rejected {body}: {message}")
  for path in ["examples/smv/handshake.smv", "examples/smv/mutex_starve.smv"] do
    require (roundTrip (← Smv.parseProgramFile path))
      s!"{path}: the packed program decodes differently"
  for (body, part) in rejected do
    match parse body with
    | .ok _ => throw (IO.userError s!"accepted {body}")
    | .error message => require (message.contains part) s!"{body}: '{message}' lacks '{part}'"
  IO.println "passed SMV reader tests"

end MCHammer.Tests.SmvReader
