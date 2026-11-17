import MCHammer.ModelCheck

/-!
# A client and a multiplier server: an invariant proved in Lean

`handshake.smv`: a client sends multiplication requests to a server, which queues up to two
answers; the server multiplies in the other order than the client, which checks every answer it
receives against the one it expects. That the queues stay aligned is for the model checker; that
the products agree is commutativity, which SAT solvers find hard: rIC3 alone takes over a minute.
Lean proves it in every state (`Invariant`), `mc_hammer` adds it to the program (`INVAR`), and
rIC3 then takes well under a second.
-/

open MCHammer Smv

namespace MCHammer.Examples.Handshake

def handshake : Program := by
  load_smv "examples/smv/handshake.smv"

local infixl:70 " * " => Expr.bin BinOp.mul
local infix:50 " ≐ " => Expr.bin BinOp.eq

theorem checked : handshake.Correct := by
  have comm : handshake.Invariant
      (handshake.var "b" * handshake.var "a" ≐ handshake.var "a" * handshake.var "b") := by
    intro π n _
    simp [Program.var, Expr.holds, Expr.eval, BinOp.eval, Int.mul_comm]
  mc_hammer

end MCHammer.Examples.Handshake

#print axioms MCHammer.Examples.Handshake.checked
