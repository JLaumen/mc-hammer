module

public import MCHammer.Smv.Tableau
public import MCHammer.Smv.Shared

@[expose] public section

/-!
# Checking counterexamples against a program

A counterexample to a specification of a program is checked against the program's semantics
directly, without its circuit: the checks cost time in the length of the trace and the size of the
program, not in the size of the translation. A compiled check: `mc_hammer` finds the traces with
rIC3 on the program's circuit, and proves acceptance by `nativeEqTrue` (`nativeCheck`); compiled,
the checks evaluate expressions with `Expr.evalFast` (`Smv.Shared`), each shared subexpression once.

A trace is a list of rows of values for a list of names; other names are `0` (`rowState`). The
names start with the declared ones in the order of their declarations (`vars`, then `ivars`), so
that the types of a row are checked in one pass (`typedB`). `Program.refutesInvar` accepts a
finite path whose last state violates an invariant specification, and `violates_of_refutesInvar`
turns acceptance into `P.Violates (.invar i)`. `Program.refutesLtl` accepts a lasso: a path whose
last state steps back to state `loop`, on which every fairness condition holds in some state of the
loop, together with guesses for the tableau of the negated LTL specification (`Ltl.toNnf`) that
`Nnf.lassoB` (`Smv/Tableau`) accepts: they predict truthfully, satisfy every until node's
acceptance condition in the loop, and make the negated specification true initially.
`violates_of_refutesLtl` turns acceptance into `P.Violates (.ltl i)` through
`Nnf.holds_of_lassoB`. `incorrect_of_violates` turns a violated specification into `P.Incorrect`.
-/

namespace MCHammer
namespace Smv

/-! ## States of a trace -/

/-- The state of a row of values for `names`: `0` for other names. -/
def rowState : List Name → List Int → State
  | n :: ns, v :: vs, x => if n = x then v else rowState ns vs x
  | _, _, _ => 0

/-- A name reads as `0` or as a value that the row lists for it. -/
private theorem rowState_cases {x : Name} : ∀ {names : List Name} {values : List Int},
    rowState names values x = 0 ∨ (x, rowState names values x) ∈ names.zip values
  | [], _ | _ :: _, [] => by simp [rowState]
  | n :: ns, v :: vs => by
      rcases rowState_cases (x := x) (names := ns) (values := vs) with h | h <;>
        simp only [rowState] <;> split <;> simp_all

/-! ## Checks of one state and one step -/

namespace Program

variable (P : Program)

/-- The assignments of kind `kind` hold in `s` with successor `t`. -/
def assignsB (kind : AssignKind) (s t : State) : Bool :=
  P.assigns.all fun a => a.kind != kind || a.holds s t

/-- `P.InitialAt s` as a Boolean (`initialB_iff`). -/
def initialB (s : State) : Bool := P.init.all (·.holdsAt s) && P.assignsB .init s s

/-- The row lists the names of the declarations `vars` first, in their order and with values of
their types, and then names whose values are Boolean. -/
def typedWalk : List (Name × Ty) → List Name → List Int → Bool
  | (x, t) :: vs, n :: ns, v :: rest => x == n && t.mem v && typedWalk vs ns rest
  | _ :: _, _, _ => false
  | [], _, rest => rest.all Ty.bool.mem

/-- The names of a row have values of their types (`typedB_spec`). -/
def typedB (names : List Name) (values : List Int) : Bool :=
  typedWalk (P.vars ++ P.ivars) names values

/-- The state of a row satisfies `P.InvarAt` (`invarB_spec`). -/
def invarB (names : List Name) (values : List Int) : Bool :=
  let s := rowState names values
  P.typedB names values && P.invar.all (·.holdsAt s) && P.assignsB .invar s s

/-- `P.TransAt s t` as a Boolean (`transB_iff`). -/
def transB (s t : State) : Bool := P.trans.all (·.holds s t) && P.assignsB .next s t

variable {P}

private theorem typedWalk_mem {x : Name} :
    ∀ {vars : List (Name × Ty)} {names : List Name} {values : List Int},
      typedWalk vars names values = true →
        ((vars.lookup x).getD .bool).mem (rowState names values x) = true
  | [], names, values, h => by
      simp only [typedWalk, List.all_eq_true] at h
      rcases rowState_cases (x := x) (names := names) (values := values) with h0 | hm
      · simp [h0, Ty.mem]
      · exact h _ (List.of_mem_zip hm).2
  | (y, t) :: vs, n :: ns, v :: rest, h => by
      simp only [typedWalk, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨rfl, ht⟩, h⟩ := h
      by_cases e : x = y
      · subst e; simp [List.lookup, rowState, ht]
      · simpa [List.lookup, rowState, show (x == y) = false from by simpa using e, Ne.symm e] using
          typedWalk_mem h
  | _ :: _, [], _, h | _ :: _, _ :: _, [], h => by simp [typedWalk] at h

private theorem typedB_spec {names : List Name} {values : List Int}
    (h : P.typedB names values = true) : P.Typed (rowState names values) :=
  fun _ => typedWalk_mem h

private theorem assignsB_iff {kind : AssignKind} {s t : State} :
    P.assignsB kind s t = true ↔ ∀ a ∈ P.assigns, a.kind = kind → a.holds s t = true := by
  simp only [assignsB, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq,
    ← Decidable.imp_iff_not_or]

private theorem initialB_iff {s : State} : P.initialB s = true ↔ P.InitialAt s := by
  simp only [initialB, InitialAt, Bool.and_eq_true, List.all_eq_true, assignsB_iff]

private theorem transB_iff {s t : State} : P.transB s t = true ↔ P.TransAt s t := by
  simp only [transB, TransAt, Bool.and_eq_true, List.all_eq_true, assignsB_iff]

private theorem invarB_spec {names : List Name} {values : List Int}
    (h : P.invarB names values = true) : P.InvarAt (rowState names values) := by
  simp only [invarB, Bool.and_eq_true, List.all_eq_true, assignsB_iff] at h
  exact ⟨typedB_spec h.1.1, h.1.2, h.2⟩

variable (P)

/-! ## Specifications -/

/-- A program that violates a specification is incorrect. -/
theorem incorrect_of_violates {s : Spec} (h : P.Violates s) : P.Incorrect := fun ⟨inv, ltl⟩ =>
  match s with
  | .invar _ => h fun p m => inv p (List.mem_of_getElem? m)
  | .ltl _ => h fun φ m => ltl φ (List.mem_of_getElem? m)

/-! ## Finite paths -/

/-- Every row satisfies `P.InvarAt` and steps to the next one. -/
def stepsB (names : List Name) : List (List Int) → Bool
  | [] => true
  | [r] => P.invarB names r
  | r :: r' :: rest => P.invarB names r && P.transB (rowState names r) (rowState names r') &&
      stepsB names (r' :: rest)

/-- `rows` is a finite path of the system whose last state violates
invariant specification `i`. -/
def refutesInvar (i : Nat) (names : List Name) (rows : List (List Int)) : Bool :=
  match P.invarSpecs[i]?, rows with
  | some p, r :: rest => P.initialB (rowState names r) && P.stepsB names (r :: rest) &&
      !p.holdsAt (rowState names ((r :: rest).getLastD r))
  | _, _ => false

variable {P}

private theorem stepsB_spec {names : List Name} : ∀ {rows : List (List Int)},
    P.stepsB names rows = true →
      (∀ k, k < rows.length → P.InvarAt (rowState names (rows.getD k []))) ∧
        ∀ k, k + 1 < rows.length →
          P.TransAt (rowState names (rows.getD k [])) (rowState names (rows.getD (k + 1) []))
  | [], _ => ⟨fun k h => by simp at h, fun k h => by simp at h⟩
  | [r], h => by
      refine ⟨fun k hk => ?_, fun k hk => by simp at hk⟩
      obtain rfl : k = 0 := by simpa using hk
      exact invarB_spec h
  | r :: r' :: rest, h => by
      simp only [stepsB, Bool.and_eq_true] at h
      obtain ⟨⟨invar, trans⟩, rest⟩ := h
      have ih := stepsB_spec rest
      refine ⟨fun k hk => ?_, fun k hk => ?_⟩
      · cases k with
        | zero => exact invarB_spec invar
        | succ k => simpa using ih.1 k (by simpa using hk)
      · cases k with
        | zero => simpa using transB_iff.mp trans
        | succ k => simpa using ih.2 k (by simpa using hk)

theorem violates_of_refutesInvar {i : Nat} {names : List Name} {rows : List (List Int)}
    (h : P.refutesInvar i names rows = true) : P.Violates (.invar i) := by
  unfold refutesInvar at h
  split at h
  next p r rest hp =>
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨init, steps⟩, last⟩ := h
    obtain ⟨invar, trans⟩ := stepsB_spec steps
    let π : Nat → State := fun k => rowState names ((r :: rest).getD k [])
    have path : P.FinitePath π rest.length :=
      ⟨by simpa [π] using (initialB_iff.mp init), fun k hk => invar k (by simp; omega),
        fun k hk => trans k (by simp; omega)⟩
    intro sat
    have := sat p (by simp [hp]) π rest.length path
    have e : (r :: rest).getLastD r = (r :: rest).getD rest.length [] := by
      rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?]
      simp [List.getD_eq_getElem?_getD]
    simp only [π, ← e] at this
    rw [this] at last; cases last
  next => simp at h

/-! ## Lassos -/

variable (P) in
/-- `rows` is a lasso of the system, fair and with guesses `guesses` for the
tableau of the negation of LTL specification `i` that make the negation true
on it. -/
def refutesLtl (i : Nat) (names : List Name) (rows : List (List Int)) (loop : Nat)
    (guesses : List (List Bool)) : Bool :=
  match P.ltlSpecs[i]? with
  | none => false
  | some φ =>
      let ψ := φ.toNnf true
      let m := rows.length
      let σ := fun k => rowState names (rows.getD k [])
      let atoms := fun k (e : Expr) => e.holdsAt (σ k)
      let g := fun k j => (guesses.getD k []).getD j false
      decide (loop < m) && P.initialB (σ 0) &&
        (List.range m).all (fun k => P.invarB names (rows.getD k []) &&
          P.transB (σ k) (σ (lassoNext m loop k))) &&
        P.fairness.all (fun e =>
          (List.range m).any fun k => decide (loop ≤ k) && e.holdsAt (σ k)) &&
        Nnf.lassoB m loop atoms g ψ

theorem violates_of_refutesLtl {i : Nat} {names : List Name} {rows : List (List Int)}
    {loop : Nat} {guesses : List (List Bool)} (h : P.refutesLtl i names rows loop guesses = true) :
    P.Violates (.ltl i) := by
  unfold refutesLtl at h
  split at h
  next => simp at h
  next φ hφ =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true,
      List.mem_range] at h
    obtain ⟨⟨⟨⟨inRange, init⟩, steps⟩, fair⟩, lasso⟩ := h
    generalize hm : rows.length = m at *
    have nonempty : 0 < m := by omega
    let σ := fun k => rowState names (rows.getD k [])
    let idx := lassoIndex m loop
    let π : Nat → State := fun k => σ (idx k)
    have hidx := lassoIndex_lt nonempty inRange
    have step := fun k => steps (idx k) (hidx k)
    have path : P.InfinitePath π :=
      ⟨initialB_iff.mp init, fun k => invarB_spec (step k).1, fun k => transB_iff.mp (step k).2⟩
    have isFair : P.Fair π := by
      intro e me K
      obtain ⟨p, hp, hloop, hholds⟩ := fair e me
      obtain ⟨j, hj, hjp⟩ := lassoIndex_hits nonempty inRange K p hloop hp
      exact ⟨j, hj, by simp only [π, idx, hjp]; exact hholds⟩
    have holds : (φ.toNnf true).Holds (atomsOf π) 0 := Nnf.holds_of_lassoB inRange lasso
    rw [Ltl.holds_toNnf_true] at holds
    intro sat
    exact holds (sat φ (by simp [hφ]) π path isFair)

end Program

end Smv
end MCHammer
