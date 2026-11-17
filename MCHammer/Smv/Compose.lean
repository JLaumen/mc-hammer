module

public import MCHammer.Smv.Simplify

@[expose] public section

/-!
# Programs proved in parts

A program is correct exactly when each of its specifications holds (`correct_iff_satisfies`), and
a specification holds exactly when the program with only that specification is correct
(`satisfies_iff_only`). Facts about the paths of `P` (`Initially`, `Invariant`, `StepInvariant`,
`InfinitelyOften`), such as its specifications proved apart, are constraints of a program that
covers it (`Covers`): `correct_of_covers` proves `P` correct from the specifications `S` proved
apart and the correctness of the covering program with `S` replaced by `TRUE` (`without`).

`A.compose B` runs a program `A` together with a component `B`. A name of `B` is the name of `A`
with the same identifier, or a new one after `A`'s (`link`). The composition has the constraints of
both and the specifications of `A`, without `A`'s assumptions about `B`: its `INVAR` constraints
that read a name that `B` assigns. `correct_compose` proves the composition correct from the
correctness of `A.guarantee B` (`B`, with `A`'s assumptions as its specifications) and of
`A.context B` (`A` under its assumptions). A path of the composition is a path of both, as the two
have its declarations and their constraints are among its constraints.
-/

namespace MCHammer
namespace Smv

namespace Program

variable (P : Program)

/-! ## Single specifications -/

/-- The program with every specification except `s` removed. -/
def only : Spec → Program
  | .invar i => { P with invarSpecs := P.invarSpecs[i]?.toList, ltlSpecs := [] }
  | .ltl i => { P with invarSpecs := [], ltlSpecs := P.ltlSpecs[i]?.toList }

/-- Every specification of the program. -/
def specs : List Spec :=
  (List.range P.invarSpecs.length).map .invar ++ (List.range P.ltlSpecs.length).map .ltl

/-- A specification holds exactly when the program restricted to it is correct. -/
theorem satisfies_iff_only : ∀ s, P.Satisfies s ↔ (P.only s).Correct
  | .invar i =>
    ⟨fun h => ⟨fun p m => h p (by simpa [only] using m), fun _ m => by simp [only] at m⟩,
      fun h p m => h.1 p (by simpa [only] using m)⟩
  | .ltl i =>
    ⟨fun h => ⟨fun _ m => by simp [only] at m, fun φ m => h φ (by simpa [only] using m)⟩,
      fun h φ m => h.2 φ (by simpa [only] using m)⟩

theorem satisfies_of_correct_only {s : Spec} (h : (P.only s).Correct) : P.Satisfies s :=
  (P.satisfies_iff_only s).mpr h

/-! ## Specifications and facts proved apart -/

/-- The variable with identifier `x`. -/
def var (x : String) : Expr := .var (P.idents.idxOf x)

/-- The program is correct exactly when each specification holds on its own. -/
theorem correct_iff_satisfies : P.Correct ↔ ∀ s, P.Satisfies s := by
  refine ⟨fun h s => ?_, fun h => ⟨fun p hp => ?_, fun φ hφ => ?_⟩⟩
  · cases s with
    | invar => exact fun p hp => h.1 p (List.mem_of_getElem? hp)
    | ltl => exact fun φ hφ => h.2 φ (List.mem_of_getElem? hφ)
  · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hp; exact h (.invar i) p hi
  · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hφ; exact h (.ltl i) φ hi

/-- An invariant specification `p` holds when it holds in every state of its program's types. -/
theorem satisfies_of_valid {i : Nat} {p : Expr} (hp : P.invarSpecs[i]? = some p)
    (h : ∀ s, P.Typed s → p.holdsAt s = true) : P.Satisfies (.invar i) := by
  intro q hq π n hπ
  rw [hp, Option.mem_some_iff] at hq
  exact hq ▸ h _ (hπ.2.1 n (Nat.le_refl n)).1

/-- `c` holds in the first state of every path (`INIT`). -/
def Initially (c : Expr) : Prop := ∀ π, P.FinitePath π 0 → c.holdsAt (π 0) = true

/-- `c` holds in every reachable state (`INVAR`). -/
def Invariant (c : Expr) : Prop := ∀ π n, P.FinitePath π n → c.holdsAt (π n) = true

/-- `c` holds on every step between reachable states (`TRANS`). -/
def StepInvariant (c : Expr) : Prop :=
  ∀ π n, P.FinitePath π (n + 1) → c.holds (π n) (π (n + 1)) = true

/-- `c` holds infinitely often on every fair infinite path (`FAIRNESS`). -/
def InfinitelyOften (c : Expr) : Prop :=
  ∀ π, P.InfinitePath π → P.Fair π → ∀ k, ∃ j, k ≤ j ∧ c.holdsAt (π j) = true

/-! The program with the constraint `c` added to `INIT`, `INVAR`, `TRANS`, or `FAIRNESS`. -/

def constrainInit (c : Expr) : Program := { P with init := c :: P.init }
def constrainInvar (c : Expr) : Program := { P with invar := c :: P.invar }
def constrainTrans (c : Expr) : Program := { P with trans := c :: P.trans }
def constrainFairness (c : Expr) : Program := { P with fairness := c :: P.fairness }

/-- The program with the specifications `S` replaced by `TRUE`. -/
def without (S : List Spec) : Program :=
  { P with invarSpecs := P.invarSpecs.mapIdx fun i p => if .invar i ∈ S then .const 1 else p
           ltlSpecs := P.ltlSpecs.mapIdx fun j φ => if .ltl j ∈ S then .atom (.const 1) else φ }

/-- Every specification is `TRUE`. -/
def allTrue : Bool :=
  P.invarSpecs.all (fun | .const 1 => true | _ => false) &&
    P.ltlSpecs.all (fun | .atom (.const 1) => true | _ => false)

/-- `c` of a specification `G F c`, `TRUE` for any other. -/
def recurrent (j : Nat) : Expr :=
  match P.ltlSpecs[j]? with
  | some (.always (.eventually (.atom c))) => c
  | _ => .const 1

/-- `Q` has the paths, fair paths, and specifications of `P`, so `P` is correct when `Q` is. -/
def Covers (Q : Program) : Prop :=
  (∀ π n, P.FinitePath π n → Q.FinitePath π n) ∧ (∀ π, P.InfinitePath π → P.Fair π → Q.Fair π) ∧
    Q.invarSpecs = P.invarSpecs ∧ Q.ltlSpecs = P.ltlSpecs

section

variable {P} {Q : Program} {c : Expr} {π : Nat → State}

theorem FinitePath.prefix {n m : Nat} (h : P.FinitePath π n) (hm : m ≤ n) :
    P.FinitePath π m :=
  ⟨h.1, fun i hi => h.2.1 i (by omega), fun i hi => h.2.2 i (by omega)⟩

theorem InfinitePath.finitePath (h : P.InfinitePath π) (n : Nat) : P.FinitePath π n :=
  ⟨h.1, fun i _ => h.2.1 i, fun i _ => h.2.2 i⟩

theorem correct_of_allTrue (h : P.allTrue = true) : P.Correct := by
  simp only [allTrue, Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨fun p hp _ _ _ => ?_, fun φ hφ _ _ _ => ?_⟩
  · have := h.1 p hp; split at this <;> simp_all [Expr.holds, Expr.eval]
  · have := h.2 φ hφ; split at this <;> simp_all [Ltl.Holds, Expr.holds, Expr.eval]

theorem invariant_of_satisfies {i : Nat} (h : P.Satisfies (.invar i)) :
    P.Invariant (P.invarSpecs.getD i (.const 1)) := by
  intro π n hπ
  cases hp : P.invarSpecs[i]? with
  | none => simp [List.getD_eq_getElem?_getD, hp, Expr.holds, Expr.eval]
  | some p => simpa [List.getD_eq_getElem?_getD, hp] using h p hp π n hπ

theorem infinitelyOften_of_satisfies {j : Nat} (h : P.Satisfies (.ltl j)) :
    P.InfinitelyOften (P.recurrent j) := by
  intro π hπ fair k
  unfold recurrent
  split
  · next hp => exact h _ hp π hπ fair k (Nat.zero_le k)
  · exact ⟨k, Nat.le_refl k, rfl⟩

theorem covers_refl : P.Covers P := ⟨fun _ _ h => h, fun _ _ h => h, rfl, rfl⟩

theorem Covers.constrainInit (h : P.Covers Q) (hc : P.Initially c) :
    P.Covers (Q.constrainInit c) := by
  refine ⟨fun π n hπ => ?_, h.2⟩
  have q := h.1 π n hπ
  refine ⟨⟨fun e he => ?_, q.1.2⟩, q.2⟩
  rcases List.mem_cons.1 he with rfl | he
  · exact hc π (hπ.prefix (Nat.zero_le n))
  · exact q.1.1 e he

theorem Covers.constrainInvar (h : P.Covers Q) (hc : P.Invariant c) :
    P.Covers (Q.constrainInvar c) := by
  refine ⟨fun π n hπ => ?_, h.2⟩
  have q := h.1 π n hπ
  refine ⟨q.1, fun i hi => ⟨(q.2.1 i hi).1, fun e he => ?_, (q.2.1 i hi).2.2⟩, q.2.2⟩
  rcases List.mem_cons.1 he with rfl | he
  · exact hc π i (hπ.prefix hi)
  · exact (q.2.1 i hi).2.1 e he

theorem Covers.constrainTrans (h : P.Covers Q) (hc : P.StepInvariant c) :
    P.Covers (Q.constrainTrans c) := by
  refine ⟨fun π n hπ => ?_, h.2⟩
  have q := h.1 π n hπ
  refine ⟨q.1, q.2.1, fun i hi => ⟨fun e he => ?_, (q.2.2 i hi).2⟩⟩
  rcases List.mem_cons.1 he with rfl | he
  · exact hc π i (hπ.prefix hi)
  · exact (q.2.2 i hi).1 e he

theorem Covers.constrainFairness (h : P.Covers Q) (hc : P.InfinitelyOften c) :
    P.Covers (Q.constrainFairness c) :=
  ⟨h.1, fun π hπ fair e he => (List.mem_cons.1 he).elim (· ▸ hc π hπ fair) (h.2.1 π hπ fair e),
    h.2.2⟩

/-- `P` is correct when it satisfies `S` and a program that covers it is correct without `S`. -/
theorem correct_of_covers {S : List Spec} (h : P.Covers Q) (hs : ∀ s ∈ S, P.Satisfies s)
    (hQ : (Q.without S).Correct) : P.Correct := by
  refine (correct_iff_satisfies P).2 fun s => if hS : s ∈ S then hs s hS else ?_
  have hQ := (correct_iff_satisfies _).1 hQ s
  cases s with
  | invar i =>
    intro p hp π n hπ
    exact hQ p (by simpa [without, hS, h.2.2.1] using hp) π n (h.1 π n hπ)
  | ltl j =>
    intro φ hφ π hπ fair
    exact hQ φ (by simpa [without, hS, h.2.2.2] using hφ) π
      ⟨(h.1 π 0 (hπ.finitePath 0)).1, fun i => (h.1 π i (hπ.finitePath i)).2.1 i (Nat.le_refl i),
        fun i => (h.1 π (i + 1) (hπ.finitePath (i + 1))).2.2 i (by omega)⟩
      (h.2.1 π hπ fair)

end

end Program

/-! ## Components -/

/-- Rename every name by `ρ` (with `simplify`, which visits shared subexpressions once). -/
def Expr.rename (ρ : Name → Name) (e : Expr) : Expr :=
  e.simplify (fun x => some (var (ρ x))) (fun x => some (next (ρ x)))

/-- Rename every name by `ρ`. -/
def Choice.rename (ρ : Name → Name) : Choice → Choice
  | expr e => expr (e.rename ρ)
  | set es => set (es.map (·.rename ρ))
  | ite c a b => ite (c.rename ρ) (a.rename ρ) (b.rename ρ)

/-- Rename every name by `ρ`. -/
def Assign.rename (ρ : Name → Name) (a : Assign) : Assign :=
  { a with var := ρ a.var, rhs := a.rhs.rename ρ }

namespace Program

variable (A B : Program)

/-- The name of `B`'s name `y` in `A.compose B`: the name of `A` with the same identifier, or
`A.idents.length + y`. -/
def link (y : Nat) : Nat :=
  let x := A.idents.idxOf (B.idents.getD y "")
  if y < B.idents.length ∧ x < A.idents.length then x else A.idents.length + y

/-- `A` with the declarations and identifiers of `B`'s names. -/
def context : Program :=
  let decl (d : Name × Ty) := (A.link B d.1, d.2)
  { A with vars := A.vars ++ B.vars.map decl, ivars := A.ivars ++ B.ivars.map decl,
           idents := A.idents ++ B.idents }

/-- The names that `B` assigns, in `A`'s numbering. -/
def outputs : Std.HashSet Name := .ofList (B.assigns.map (A.link B ·.var))

/-- `e` reads a name of `out`, visiting shared subexpressions once. -/
def readsAny (out : Std.HashSet Name) (e : Expr) : Bool :=
  (e.foldSeen namesLeaf (fun b x => b || out.contains x) (false, {})).1

/-- `B` in `A`'s numbering, with `A`'s assumptions about `B`, its `INVAR` constraints that read a
name that `B` assigns, as its specifications. -/
def guarantee : Program :=
  let ρ := A.link B
  { A.context B with
    assigns := B.assigns.map (·.rename ρ)
    init := B.init.map (·.rename ρ)
    invar := B.invar.map (·.rename ρ)
    trans := B.trans.map (·.rename ρ)
    fairness := B.fairness.map (·.rename ρ)
    invarSpecs := A.invar.filter (readsAny (A.outputs B))
    ltlSpecs := []
    specNames := [] }

/-- `A` and the component `B` together, with `A`'s specifications and without `A`'s assumptions
about `B`, which `B` guarantees. -/
def compose : Program :=
  let G := A.guarantee B
  { A.context B with
    assigns := A.assigns ++ G.assigns
    init := A.init ++ G.init
    invar := A.invar.filter (!readsAny (A.outputs B) ·) ++ G.invar
    trans := A.trans ++ G.trans
    fairness := A.fairness ++ G.fairness
    symbols := A.symbols ++ B.symbols }

variable {A B} {π : Nat → State} {n : Nat}

/-- A path of the composition is a path of `A.guarantee B`. -/
theorem finitePath_guarantee (hπ : (A.compose B).FinitePath π n) :
    (A.guarantee B).FinitePath π n :=
  ⟨⟨fun e he => hπ.1.1 e (List.mem_append_right _ he),
      fun a ha => hπ.1.2 a (List.mem_append_right _ ha)⟩,
    fun i hi => ⟨(hπ.2.1 i hi).1, fun e he => (hπ.2.1 i hi).2.1 e (List.mem_append_right _ he),
      fun a ha => (hπ.2.1 i hi).2.2 a (List.mem_append_right _ ha)⟩,
    fun i hi => ⟨fun e he => (hπ.2.2 i hi).1 e (List.mem_append_right _ he),
      fun a ha => (hπ.2.2 i hi).2 a (List.mem_append_right _ ha)⟩⟩

/-- A state of a path of the composition satisfies `A`'s assumptions, which `B` guarantees. -/
theorem invarAt_context (hG : (A.guarantee B).InvariantsHold) (hπ : (A.compose B).FinitePath π n) :
    (A.context B).InvarAt (π n) := by
  have hn := hπ.2.1 n (Nat.le_refl n)
  refine ⟨hn.1, fun e he => ?_, fun a ha hk => hn.2.2 a (List.mem_append_left _ ha) hk⟩
  by_cases hg : readsAny (A.outputs B) e
  · exact hG e (List.mem_filter.2 ⟨he, hg⟩) π n (finitePath_guarantee hπ)
  · exact hn.2.1 e (List.mem_append_left _ (List.mem_filter.2 ⟨he, by simpa using hg⟩))

/-- `A`'s specifications hold in the composition when `B` guarantees `A`'s assumptions and `A` is
correct under them. -/
theorem correct_compose (hG : (A.guarantee B).Correct) (hA : (A.context B).Correct) :
    (A.compose B).Correct := by
  have init {s : State} (hs : (A.compose B).InitialAt s) : (A.context B).InitialAt s :=
    ⟨fun e he => hs.1 e (List.mem_append_left _ he), fun a ha => hs.2 a (List.mem_append_left _ ha)⟩
  have trans {s t : State} (hs : (A.compose B).TransAt s t) : (A.context B).TransAt s t :=
    ⟨fun e he => hs.1 e (List.mem_append_left _ he), fun a ha => hs.2 a (List.mem_append_left _ ha)⟩
  refine ⟨fun p hp π n hπ =>
      hA.1 p hp π n ⟨init hπ.1, fun i hi => ?_, fun i hi => trans (hπ.2.2 i hi)⟩,
    fun φ hφ π hπ fair => hA.2 φ hφ π ⟨init hπ.1, fun i => ?_, fun i => trans (hπ.2.2 i)⟩
      fun e he => fair e (List.mem_append_left _ he)⟩
  · exact invarAt_context hG.1 (hπ.prefix hi)
  · exact invarAt_context hG.1 (hπ.finitePath i)

end Program
end Smv
end MCHammer
