import MCHammer.ModelCheck

/-!
# A round-robin arbiter

`clients` clients request a shared resource; a one-hot token passes round the ring, rotating by
one each cycle, and the arbiter grants the first requesting client from the token on. A request
stays pending until it is granted. At most one client holds a grant, and every request of the last
client is eventually granted; `skipping`, which ignores the last client's requests, never grants it.
Change `clients` to scale it.
-/

open MCHammer

namespace MCHammer.Examples.Arbiter

local notation "clients" => 16

structure State where
  token : BitVec clients
  grant : BitVec clients
  pending : BitVec clients

/-- The first set bit of `req` from the token's position on, round the ring, as a one-hot word:
the lowest set bit of the requests from the token on, followed by all of them, folded back. -/
def pick (token req : BitVec clients) : BitVec clients :=
  let rot := (req ++ req) &&& ~~~((0#clients ++ token) - 1#(2 * clients))
  let low := rot &&& (0 - rot)
  low.extractLsb' 0 clients ||| low.extractLsb' clients clients

def step (s : State) (req : BitVec clients) : State :=
  let grant := pick s.token (s.pending ||| req)
  { token := s.token.rotateLeft 1, grant, pending := (s.pending ||| req) &&& ~~~grant }

def arbiter : Machine State (BitVec clients) := ⟨⟨1, 0, 0⟩, step⟩

/-- The arbiter with the last client's requests dropped. -/
def skipping : Machine State (BitVec clients) :=
  ⟨⟨1, 0, 0⟩, fun s req => step s (req &&& BitVec.allOnes clients >>> 1)⟩

open Machine.Ltl in
/-- At most one grant, and the token stays one-hot (`G p`, proved as `Always p`). -/
theorem one_grant : arbiter.Satisfies (always (atom fun s _ =>
    s.grant &&& (s.grant - 1) = 0 ∧ s.token ≠ 0 ∧ s.token &&& (s.token - 1) = 0)) := by
  mc_hammer [pick]

open Machine.Ltl in
/-- Every request of the last client is eventually granted. -/
def served : Machine.Ltl State (BitVec clients) :=
  always (implies (atom fun _ req => req.getLsbD (clients - 1))
    (eventually (atom fun s _ => s.grant.getLsbD (clients - 1))))

theorem arbiter_served : arbiter.Satisfies served := by
  mc_hammer [pick]

theorem skipping_unserved : skipping.Violates served := by
  mc_hammer [pick, step]

end MCHammer.Examples.Arbiter

#print axioms MCHammer.Examples.Arbiter.one_grant
#print axioms MCHammer.Examples.Arbiter.arbiter_served
#print axioms MCHammer.Examples.Arbiter.skipping_unserved
