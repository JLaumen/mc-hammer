import MCHammer.ModelCheck

/-!
# Multiplier registers: facts proved in Lean

Two registers hold products of the same 8-bit operands, multiplied in opposite orders, so they
agree because multiplication commutes: hard for SAT solvers, one `simp` for Lean. `pipes` latches
the products every step and states commutativity as a specification, which `smv_valid` turns into
a statement about every state of the program's types. `seeded` loads the products at reset and
then counts both registers up alike, so commutativity is needed only in the first state
(`Initially`). `mc_hammer` adds each fact to the program (`INVAR`, `INIT`) and checks the rest.
-/

open MCHammer Smv

namespace MCHammer.Examples.Multiply

def pipes : Program := smv {
  MODULE main
  VAR
    a : 0..255; b : 0..255;     -- the operands (unassigned: free)
    x : 0..65025; y : 0..65025;
  ASSIGN
    init(x) := 0; init(y) := 0;
    next(x) := a * b; next(y) := b * a;
  INVARSPEC NAME comm := a * b = b * a
  INVARSPEC NAME agree := x = y
}

theorem pipes_correct : pipes.Correct := by
  have comm : pipes.Satisfies (pipes.spec "comm") := by
    smv_valid
    intro s _
    simp [Expr.holds, Expr.eval, BinOp.eval, Int.mul_comm]
  mc_hammer

def seeded : Program := smv {
  MODULE main
  VAR
    a : 0..255; b : 0..255;
    x : 0..65535; y : 0..65535;
  ASSIGN
    init(x) := a * b; init(y) := b * a;
    next(x) := (x + 1) mod 65536; next(y) := (y + 1) mod 65536;
  INVARSPEC NAME agree := x = y
}

local infixl:70 " * " => Expr.bin BinOp.mul
local infix:50 " ≐ " => Expr.bin BinOp.eq

theorem seeded_correct : seeded.Correct := by
  have comm : seeded.Initially
      (seeded.var "a" * seeded.var "b" ≐ seeded.var "b" * seeded.var "a") := by
    intro π _
    simp [Program.var, Expr.holds, Expr.eval, BinOp.eval, Int.mul_comm]
  mc_hammer

end MCHammer.Examples.Multiply

#print axioms MCHammer.Examples.Multiply.pipes_correct
#print axioms MCHammer.Examples.Multiply.seeded_correct
