import MCHammer.ModelCheck

/-!
# An arbiter and its clients: composition

`clients` keeps a shared counter of two clients' turns correct, assuming that the arbiter never
grants both (`INVAR !(g1 & g2)`), and `arbiter` is the real arbiter.
`clients.compose arbiter` is the system of both, with the arbiter in place of the assumption;
`mc_hammer` proves that the arbiter meets the assumption and that the clients are correct under it,
one rIC3 run each.
-/

open MCHammer Smv

namespace MCHammer.Examples.Compose

/-- A round-robin arbiter for two clients. -/
def arbiter : Program := smv {
  MODULE main
  VAR
    r1 : boolean;  r2 : boolean;    -- requests
    g1 : boolean;  g2 : boolean;    -- grants
    last2 : boolean;                -- client 2 was granted last
  ASSIGN
    init(g1) := FALSE;  init(g2) := FALSE;  init(last2) := FALSE;
    next(g1) := r1 & (!r2 | last2);
    next(g2) := r2 & (!r1 | !last2);
    next(last2) := next(g2) | (last2 & !next(g1));
}

/-- Two clients that take turns when granted, and a shared counter of their turns. -/
def clients : Program := smv {
  MODULE main
  VAR
    g1 : boolean;  g2 : boolean;    -- grants, from the arbiter
    n1 : 0..7;  n2 : 0..7;          -- each client's turns
    total : 0..7;                   -- the shared counter
  INVAR !(g1 & g2)                  -- assumed of the arbiter
  ASSIGN
    init(n1) := 0;  init(n2) := 0;  init(total) := 0;
    next(n1) := g1 ? (n1 + 1) mod 8 : n1;
    next(n2) := g2 ? (n2 + 1) mod 8 : n2;
    next(total) := g1 | g2 ? (total + 1) mod 8 : total;
  INVARSPEC NAME counted := total = (n1 + n2) mod 8
}

theorem counted : (clients.compose arbiter).Correct := by
  mc_hammer

end MCHammer.Examples.Compose

#print axioms MCHammer.Examples.Compose.counted
