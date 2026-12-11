module

public import MCHammer.Aig
public import MCHammer.Machine.Blast

@[expose] public section

/-!
# The circuit of a reflected machine

`Netlist.toCircuit N` is the circuit that rIC3 checks for a reflected machine `N`: input `k` is
variable `k + 1` and holds bit `k` of the packed input, latch `j` is variable `nI + 1 + j` and holds
bit `j` of the packed state, resetting to bit `j` of the reset, and the AND gates follow, built by
`Term.blast` for the next-state word, the bad bit and the constraint bit with one cache of shared
nodes (`Netlist.build`). The next-state literals are the latches' next literals, the bad bit is
the one bad literal, and the constraint bit the one constraint literal. The gates are checked to be
`ordered` at run time; a netlist whose gates fail the check, which does not happen, has the unsafe
circuit `failed`.

`Netlist.obeys_of_isSafe`: a netlist whose circuit is safe obeys its property. A run of the netlist
is a trace of the circuit whose states give the inputs and latches the run's bits and the gates
the values their operands compute (`Aig.extend`): `Term.blast_means` gives the next-state, bad and
constraint literals the values of the netlist's terms there.
-/

namespace MCHammer.Machine

open Aiger Aig

/-- The positive literals of the `n` variables from `first` on. -/
def varLits (first n : Nat) : List Nat := (List.range n).map fun j => 2 * (first + j)

namespace Netlist

variable {nS nI : Nat}

/-- The next-state literals, the bad literal and the constraint literal, built on an `Aig` whose
atoms are the inputs (`1 … nI`) and the latches (`nI + 1 … nI + nS`). -/
def build (N : Netlist nS nI) : StateM Aig (List Nat × Nat × Nat) := do
  let sl := varLits (nI + 1) nS
  let il := varLits 1 nI
  (do return (← N.next.blast sl il, ← N.bad.blast sl il, ← N.constr.blast sl il) :
    BlastM nS nI _).run' {}

/-- The circuit of the literals `r` that `build` returns and the gates `aig` it built. -/
def circuitOf (N : Netlist nS nI) (r : List Nat × Nat × Nat) (aig : Aig) : Circuit where
  maxVar := aig.base + aig.gates.size
  inputs := (varLits 1 nI).toArray
  latches := (List.range nS).toArray.map fun j =>
    { current := 2 * (nI + 1 + j), next := r.1.getD j 0, reset := constLit (N.init.getLsbD j) }
  ands := aig.andGates
  bad := #[r.2.1]
  constraints := #[r.2.2]

/-- The circuit of a netlist whose gates are not ordered: unsafe and not live, from its only
state. -/
def failed : Circuit where
  maxVar := 0
  bad := #[1]
  justice := #[#[]]

/-- The circuit of a netlist. -/
def toCircuit (N : Netlist nS nI) : Circuit :=
  let built := N.build { base := nI + nS }
  if built.2.ordered then N.circuitOf built.1 built.2 else failed

/-- `failed` is not safe. -/
theorem not_isSafe_failed : ¬ failed.IsSafe := by
  intro h
  have trace : failed.system.FiniteTrace (fun _ => 0) 0 :=
    ⟨⟨fun _ m => by simp [failed] at m, fun _ m => by simp [failed] at m⟩,
      ⟨fun _ m => by simp [failed] at m, fun _ m => by simp [failed] at m⟩, nofun⟩
  have := h _ 0 trace 1 (by simp [Circuit.safetyProperties, failed])
  simp [Lit.evalAt] at this

/-- `failed` is not live. -/
theorem not_isLive_failed : ¬ failed.IsLive := by
  intro h
  obtain ⟨_, _, m, _⟩ := h (fun _ => 0) (by
    simp [TransitionSystem.InfiniteTrace, Circuit.system, Circuit.toTransitionSystem,
      Circuit.CombinationalAt, Circuit.IsResetAt, Circuit.IsTransitionAt,
      Circuit.ConstraintsHoldAt, failed]) []
    (by simp [Circuit.system, Circuit.toTransitionSystem, Circuit.liveGroups, Circuit.liveGroupsBy,
      failed]; exact List.mem_singleton.mpr rfl)
  simp at m

/-- The literals of variables that hold the bits of a word denote it. -/
theorem varLits_denotes {σ : Nat → Bool} {first : Nat} {v : BitVec w} (hfirst : 0 < first)
    (h : ∀ j, j < w → σ (first + j) = v.getLsbD j) :
    Kind.Denotes σ (.bv w) (varLits first w) v := by
  refine Blast.denotes_of_getD (by simp [varLits]) fun j hj => ?_
  rw [varLits, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj,
    Option.map_some, Option.getD_some, Lit.eval_two_mul (by omega), h j hj]

/-- In a valuation sound for the gates that `build` adds, its literals denote the netlist's terms,
when the state and input variables hold the bits of the state and the input. -/
theorem build_means (N : Netlist nS nI) {σ : Nat → Bool} {s : BitVec nS} {i : BitVec nI}
    (hs : ∀ j, j < nS → σ (nI + 1 + j) = s.getLsbD j)
    (hi : ∀ k, k < nI → σ (1 + k) = i.getLsbD k) :
    Means σ N.build fun r =>
      Kind.Denotes σ (.bv nS) r.1 (N.next.eval s i) ∧ Kind.Denotes σ .bool r.2.1 (N.bad.eval s i) ∧
        Kind.Denotes σ .bool r.2.2 (N.constr.eval s i) := by
  have hs' := varLits_denotes (by omega) hs
  have hi' := varLits_denotes (by omega) hi
  exact .bind ((MeansC.bind (Q := fun r => Kind.Denotes σ (.bv nS) r.1 (N.next.eval s i) ∧
      Kind.Denotes σ .bool r.2.1 (N.bad.eval s i) ∧ Kind.Denotes σ .bool r.2.2 (N.constr.eval s i))
    (Term.blast_means hs' hi' N.next) fun _ =>
    .bind (Term.blast_means hs' hi' N.bad) fun _ =>
    .bind (Term.blast_means hs' hi' N.constr) fun _ =>
    .pure fun hc hb hn => ⟨hn, hb, hc⟩) {}) fun _ =>
    .pure fun h => (h fun _ _ he => by simp at he).1

/-- A netlist whose circuit is safe obeys its property. -/
theorem obeys_of_isSafe (N : Netlist nS nI) (h : N.toCircuit.IsSafe) : N.Obeys := by
  intro s i run n hpre
  have hord : (N.build { base := nI + nS }).2.ordered = true := Bool.of_not_eq_false fun hb =>
    not_isSafe_failed (by simp only [toCircuit, hb] at h; exact h)
  simp only [toCircuit, hord, ite_true] at h
  generalize hbuilt : N.build { base := nI + nS } = built at h hord
  obtain ⟨r, aig⟩ := built
  simp only at h hord
  have hbase : aig.base = nI + nS := by
    have := (N.build_means (σ := fun _ => false) (s := 0) (i := 0) (by simp) (by simp)
      { base := nI + nS }).1
    rwa [hbuilt] at this
  -- The circuit's state in cycle `k` of the run.
  let atoms (k v : Nat) : Bool :=
    if v ≤ nI then (i k).getLsbD (v - 1) else (s k).getLsbD (v - (nI + 1))
  let σ (k : Nat) := aig.extend (atoms k)
  let c := N.circuitOf r aig
  have hmax : c.maxVar = aig.base + aig.gates.size := rfl
  let trace (k : Nat) : c.Assignment := c.pack (σ k)
  have evalAt (k : Nat) (l : Lit) : Lit.evalAt (trace k) l = Lit.eval (σ k) l :=
    Circuit.evalAt_pack_extend hmax _ l
  have values (k : Nat) := by
    have := (N.build_means (σ := σ k) (s := s k) (i := i k)
      (fun j hj => by
        simp only [σ, extend_atom _ _ (show nI + 1 + j ≤ aig.base by omega), atoms]
        rw [ite_eq_right (by omega)]; congr 1; omega)
      (fun k' hk' => by
        simp only [σ, extend_atom _ _ (show 1 + k' ≤ aig.base by omega), atoms]
        rw [ite_eq_left (by omega)]; congr 1; omega)
      { base := nI + nS }).2
    rw [hbuilt] at this
    exact (this (extend_sound hord _)).2
  have comb (k : Nat) : c.CombinationalAt (trace k) :=
    Circuit.combinationalAt_pack_extend hmax rfl hord _
  have latchVar {latch : Latch} (mem : latch ∈ c.latches) :
      ∃ j, j < nS ∧ latch = ⟨2 * (nI + 1 + j), r.1.getD j 0, constLit (N.init.getLsbD j)⟩ := by
    simpa [c, circuitOf, eq_comm] using mem
  have current (k j : Nat) (hj : j < nS) :
      (trace k).getLsbD (Lit.var (2 * (nI + 1 + j))) = (s k).getLsbD j := by
    rw [Lit.var, Nat.mul_div_cancel_left _ (by omega),
      Circuit.getLsbD_pack (show nI + 1 + j ≤ c.maxVar by omega)]
    simp only [σ, extend_atom _ _ (show nI + 1 + j ≤ aig.base by omega), atoms]
    rw [ite_eq_right (by omega)]; congr 1; omega
  have constraint (k : Nat) (hk : k ≤ n) : c.system.constraint (trace k) :=
    ⟨comb k, fun l mem => by
      simp only [c, circuitOf, List.mem_toArray, List.mem_singleton] at mem
      subst mem
      rw [evalAt, (values k).2.2]
      exact hpre k hk⟩
  have finite : c.system.FiniteTrace trace n := by
    refine ⟨⟨comb 0, fun latch mem => ?_⟩, constraint 0 (Nat.zero_le n), fun k hk =>
      ⟨fun latch mem => ?_, constraint (k + 1) hk⟩⟩
    · obtain ⟨j, hj, rfl⟩ := latchVar mem
      rw [current 0 j hj, evalAt, eval_constLit, run.1]; rfl
    · obtain ⟨j, hj, rfl⟩ := latchVar mem
      rw [current (k + 1) j hj, evalAt, eval_getD, (values k).1.2, BitVec.testBit_toNat,
        run.2 k]; rfl
  have safe := h trace n finite r.2.1 (by
    simp [Circuit.safetyProperties, circuitOf])
  rw [evalAt, (values n).2.1] at safe
  exact safe

end Netlist

end MCHammer.Machine
