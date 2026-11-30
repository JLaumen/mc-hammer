module

public import MCHammer.Smv.Compose
public import MCHammer.Smv.Reduce

@[expose] public section

/-!
# Bounds of unbounded integers

A program with an unbounded `integer` name has no circuit. `P.bound b` gives each `integer` name
`x` with an entry `(x, lo, hi)` in `b` the type `lo..hi`; its paths are paths of `P`. When the
bounds `b` of state names hold initially, and every step from a state within them stays within
them and starts from inputs within the bounds `ib` (`P.Bounded b ib`), every path of `P` is one of
`P.bound (b ++ ib)` up to the inputs of its last state, which nothing else reads (`P.unread`,
decided by a compiled check), so `P` is correct when `P.bound (b ++ ib)` is (`correct_of_bound`).
An envelope (`P.Envelope b ib r`) needs the step to stay within the bounds only from the states
where the region `r` holds, which `P.envelope b ib r` checks as its last invariant specification
(`correct_of_envelope`). An envelope of `P` with only some of its constraints and
assignments (`P.restrict`), and an envelope of each bound with the others as a region
(`envelope_cons`, `envelope_of_and_bounds`), of the inputs' bounds with only those of state names
as a region (`envelope_of_inputs`), are one of `P` (`envelope_of_restrict`).
-/

namespace MCHammer
namespace Smv

/-- The values of `s` lie in the intervals of `b`. -/
def InBounds (b : List (Name × Int × Int)) (s : State) : Prop :=
  ∀ e ∈ b, e.2.1 ≤ s e.1 ∧ s e.1 ≤ e.2.2

/-- An expression that holds where the values lie in the intervals of `b`
(`holdsAt_boundsExpr`). -/
def boundsExpr (b : List (Name × Int × Int)) : Expr :=
  b.foldr (fun (x, lo, hi) e => .bin .and (.bin .and (.bin .le (.const lo) (.var x))
    (.bin .le (.var x) (.const hi))) e) (.const 1)

theorem holdsAt_boundsExpr {s : State} {b} : (boundsExpr b).holdsAt s = true ↔ InBounds b s := by
  induction b with
  | nil => simp [boundsExpr, InBounds, Expr.holds, Expr.eval, truth]
  | cons e b ih =>
    obtain ⟨x, lo, hi⟩ := e
    simp only [Expr.holds, truth, bne_iff_ne, ne_eq] at ih
    simp [boundsExpr, InBounds, Expr.holds, Expr.eval, BinOp.eval, truth, ofBool] at ih ⊢
    simp only [ih, and_assoc]
    exact ⟨fun ⟨h₁, h₂, h⟩ => ⟨of_decide_eq_true h₁, of_decide_eq_true h₂, h⟩,
      fun ⟨h₁, h₂, h⟩ => ⟨decide_eq_true h₁, decide_eq_true h₂, h⟩⟩

/-- The type `t` of `x`, with the interval of `x` in `b` if `t` is `integer`. -/
def Ty.bound (b : List (Name × Int × Int)) (x : Name) : Ty → Ty
  | .integer => match b.find? (·.1 == x) with
    | some (_, lo, hi) => .range lo hi
    | none => .integer
  | t => t

/-- The elements of `l` whose entries in `m` are `true`. -/
def keep : List Bool → List α → List α
  | true :: m, a :: l => a :: keep m l
  | false :: m, _ :: l => keep m l
  | _, _ => []

private theorem mem_of_mem_keep : ∀ {m : List Bool} {l : List α} {a : α}, a ∈ keep m l → a ∈ l
  | true :: _, _ :: _, _, .head _ => .head _
  | true :: _, _ :: _, _, .tail _ h | false :: _, _ :: _, _, h => .tail _ (mem_of_mem_keep h)

namespace Program

variable (P : Program) (b ib : List (Name × Int × Int)) (r : Expr)

/-- `P`'s declarations with only the constraints and assignments that the masks keep. -/
def restrict (mi mv mt ma : List Bool) : Program :=
  { vars := P.vars, ivars := P.ivars, init := keep mi P.init, invar := keep mv P.invar,
    trans := keep mt P.trans, assigns := keep ma P.assigns }

/-- The program with the `integer` names of `b` restricted to their intervals. -/
def bound : Program :=
  let narrow (d : Name × Ty) := (d.1, d.2.bound b d.1)
  { P with vars := P.vars.map narrow, ivars := P.ivars.map narrow }

/-- `P.bound (b ++ ib)` with the region `r` as its last invariant specification, named
`within`. -/
def envelope : Program :=
  { P.bound (b ++ ib) with invarSpecs := P.invarSpecs ++ [r]
                           specNames := P.specNames ++ [("within", .invar P.invarSpecs.length)] }

/-- The bounds `b` hold in the initial states, and a step from a state within them where `r`
holds stays within them and starts from inputs within the bounds `ib`. -/
def Envelope : Prop :=
  (∀ s, P.InitialAt s → P.InvarAt s → InBounds b s) ∧
    ∀ s t, P.InvarAt s → InBounds b s → r.holdsAt s = true → P.InvarAt t → P.TransAt s t →
      InBounds b t ∧ InBounds ib s

/-- The bounds `b` hold in the initial states, and a step from a state within them stays within
them and starts from inputs within the bounds `ib`. -/
def Bounded : Prop := P.Envelope b ib (.const 1)

/-- The names of `ib` are `integer` names that `b` does not bound, with nonempty intervals, that
nothing reads but the steps out of a state: neither `INIT`, `INVAR`, the invariant specifications,
`r`, nor the next state of a step (`unread_spec`). A step that leaves no state, the last of a
path, can then take any value of their intervals. -/
def unread : Bool :=
  let now := ({ init := P.init ++ P.invar ++ P.invarSpecs ++ r :: (P.assignExprs .init ++
    P.assignExprs .invar) } : Program).names
  let next := ({ trans := P.trans ++ P.assignExprs .next } : Program).nextNames
  ib.all fun (x, lo, hi) => decide (lo ≤ hi) && P.typeOf x == .integer && !b.any (·.1 == x) &&
    !now.contains x && !next.contains x

variable {P b ib r}

theorem envelope_of_restrict {mi mv mt ma : List Bool} {Q : Program}
    (hQ : P.restrict mi mv mt ma = Q)
    (h : Q.Envelope b ib r) : P.Envelope b ib r := by
  subst hQ
  have hi {s} : P.InvarAt s → (P.restrict mi mv mt ma).InvarAt s := fun ⟨ht, hv, ha⟩ =>
    ⟨ht, fun e he => hv e (mem_of_mem_keep he), fun a he => ha a (mem_of_mem_keep he)⟩
  exact ⟨fun s ⟨h1, h2⟩ hs => h.1 s ⟨fun e he => h1 e (mem_of_mem_keep he),
      fun a he => h2 a (mem_of_mem_keep he)⟩ (hi hs),
    fun s t hs hb hr ht ⟨h1, h2⟩ => h.2 s t (hi hs) hb hr (hi ht)
      ⟨fun e he => h1 e (mem_of_mem_keep he), fun a he => h2 a (mem_of_mem_keep he)⟩⟩

theorem envelope_nil : P.Envelope [] [] r :=
  ⟨fun _ _ _ _ => nofun, fun _ _ _ _ _ _ _ => ⟨nofun, nofun⟩⟩

private theorem inBounds_cons {e} {s : State} :
    InBounds (e :: b) s ↔ InBounds [e] s ∧ InBounds b s := by
  simp [InBounds]

theorem envelope_cons {e} (h₁ : P.Envelope [e] [] r) (h₂ : P.Envelope b ib r) :
    P.Envelope (e :: b) ib r := by
  refine ⟨fun s hi hv => inBounds_cons.2 ⟨h₁.1 s hi hv, h₂.1 s hi hv⟩,
    fun s t hs hb hr ht hst => ?_⟩
  have hb := inBounds_cons.1 hb
  exact ⟨inBounds_cons.2 ⟨(h₁.2 s t hs hb.1 hr ht hst).1, (h₂.2 s t hs hb.2 hr ht hst).1⟩,
    (h₂.2 s t hs hb.2 hr ht hst).2⟩

theorem envelope_cons_input {e} (h₁ : P.Envelope [] [e] r) (h₂ : P.Envelope b ib r) :
    P.Envelope b (e :: ib) r :=
  ⟨h₂.1, fun s t hs hb hr ht hst => ⟨(h₂.2 s t hs hb hr ht hst).1, inBounds_cons.2
    ⟨(h₁.2 s t hs nofun hr ht hst).2, (h₂.2 s t hs hb hr ht hst).2⟩⟩⟩

/-- The bounds of inputs, and those of state names where the inputs are within theirs. -/
theorem envelope_of_inputs (hi : P.Envelope [] ib r)
    (hs : P.Envelope b [] (.bin .and r (boundsExpr ib))) : P.Envelope b ib r := by
  refine ⟨hs.1, fun s t hv hb hr ht hst => ?_⟩
  have hib := (hi.2 s t hv nofun hr ht hst).2
  refine ⟨(hs.2 s t hv hb ?_ ht hst).1, hib⟩
  have := holdsAt_boundsExpr.2 hib
  simp_all [Expr.holds, Expr.eval, BinOp.eval, truth, ofBool]

theorem envelope_of_and_bounds (h : P.Envelope b ib (.bin .and r (boundsExpr b))) :
    P.Envelope b ib r :=
  ⟨h.1, fun s t hs hb hr ht hst => h.2 s t hs hb (by
    have hb := holdsAt_boundsExpr.2 hb
    simp_all [Expr.holds, Expr.eval, BinOp.eval, truth, ofBool]) ht hst⟩

private theorem typeOf_bound (x : Name) : (P.bound b).typeOf x = (P.typeOf x).bound b x := by
  suffices ∀ l : List (Name × Ty), (l.map fun d => (d.1, d.2.bound b d.1)).lookup x =
      (l.lookup x).map (Ty.bound b x) by
    simp only [typeOf, bound, ← List.map_append, this]
    cases (P.vars ++ P.ivars).lookup x <;> rfl
  intro l
  induction l with
  | nil => rfl
  | cons d l ih =>
    obtain ⟨y, t⟩ := d
    simp only [List.map_cons, List.lookup_cons]
    split <;> simp_all

/-- A state of `P` whose values lie in the first interval that `b` gives each name is one of
`P.bound b`. -/
private theorem invarAt_bound {s : State} (h : P.InvarAt s)
    (hb : ∀ x lo hi, b.find? (·.1 == x) = some (x, lo, hi) → lo ≤ s x ∧ s x ≤ hi) :
    (P.bound b).InvarAt s := by
  refine ⟨fun x => ?_, h.2⟩
  rw [typeOf_bound]
  have := h.1 x
  unfold Ty.bound
  split <;> try split
  · next y lo hi he =>
    obtain rfl : y = x := by simpa using List.find?_some he
    simp_all [Ty.mem]
  all_goals simp_all

private theorem first_of_inBounds {s : State} (hb : InBounds b s) (hib : InBounds ib s) :
    ∀ x lo hi, (b ++ ib).find? (·.1 == x) = some (x, lo, hi) → lo ≤ s x ∧ s x ≤ hi :=
  fun _ _ _ he => (List.mem_append.1 (List.mem_of_find?_eq_some he)).elim (hb _) (hib _)

/-- `s` with each name of `ib` at the lower end of its first interval. -/
private def clamp (ib : List (Name × Int × Int)) (s : State) : State := fun x =>
  match ib.find? (·.1 == x) with
  | some e => e.2.1
  | none => s x

private theorem clamp_of_not_mem {s : State} {x : Name} (h : ∀ e ∈ ib, e.1 ≠ x) :
    clamp ib s x = s x := by
  have hn : ib.find? (·.1 == x) = none := List.find?_eq_none.2 fun e he => by simpa using h e he
  simp only [clamp, hn]

private theorem unread_spec (hu : P.unread b ib r = true) {e} (he : e ∈ ib) :
    e.2.1 ≤ e.2.2 ∧ P.typeOf e.1 = .integer ∧ (∀ e' ∈ b, e'.1 ≠ e.1) ∧
    (∀ c ∈ P.init ++ P.invar ++ P.invarSpecs ++ r :: (P.assignExprs .init ++
      P.assignExprs .invar), e.1 ∉ c.names) ∧
    ∀ c ∈ P.trans ++ P.assignExprs .next, e.1 ∉ c.nextNames := by
  simp only [unread, names, nextNames, declared, List.all_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true', List.any_eq_false, List.contains_eq_mem,
    decide_eq_false_iff_not, List.mem_eraseDups, List.mem_append, List.mem_flatMap] at hu
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hu e he
  refine ⟨h1, h2, fun e' he' h => h3 e' he' (by simp [h]), fun c hc hn => h4 (.inl (.inr
    ⟨c, by simpa only [List.mem_append, List.not_mem_nil, or_false] using hc, hn⟩)),
    fun c hc hn => h5 ⟨c, by simpa using hc, hn⟩⟩

private theorem holdsAt_clamp (hu : P.unread b ib r = true) {c : Expr} {s : State}
    (hc : c ∈ P.init ++ P.invar ++ P.invarSpecs ++ r :: (P.assignExprs .init ++
      P.assignExprs .invar)) : c.holdsAt (clamp ib s) = c.holdsAt s :=
  Expr.holds_congr fun _ hn =>
    have h := clamp_of_not_mem fun _ he h => (unread_spec hu he).2.2.2.1 c hc (h ▸ hn)
    ⟨h, h⟩

private theorem assigns_clamp (hu : P.unread b ib r = true) {s : State} {k : AssignKind}
    (hk : k = .init ∨ k = .invar) (h : ∀ a ∈ P.assigns, a.kind = k → a.holds s s = true) :
    ∀ a ∈ P.assigns, a.kind = k → a.holds (clamp ib s) (clamp ib s) = true := by
  intro a ha hak
  have hc : a.expr ∈ P.assignExprs k := List.mem_filterMap.2 ⟨a, ha, by simp [hak]⟩
  rw [← a.expr_holds, ← Expr.holdsAt, holdsAt_clamp hu (by rcases hk with rfl | rfl <;> simp [hc]),
    Expr.holdsAt, a.expr_holds, h a ha hak]

private theorem holds_clamp_next (hu : P.unread b ib r = true) {c : Expr}
    (hc : c ∈ P.trans ++ P.assignExprs .next) {s t : State} :
    c.holds s (clamp ib t) = c.holds s t := by
  simp only [Expr.holds, c.eval_congr_next fun n hn =>
    clamp_of_not_mem (s := t) fun e he h => (unread_spec hu he).2.2.2.2 c hc (h ▸ hn)]

/-- A path of `P` within the bounds, whose steps start from inputs within `ib`, with its last
state clamped (`clamp`) is a path of `P.bound (b ++ ib)`. -/
private theorem path_clamp (hu : P.unread b ib r = true) {π : Nat → State} {n : Nat}
    (hπ : P.FinitePath π n) (hb : ∀ i ≤ n, InBounds b (π i)) (hi : ∀ i < n, InBounds ib (π i)) :
    (P.bound (b ++ ib)).FinitePath (fun i => if i = n then clamp ib (π n) else π i) n := by
  have invar {s} (h : P.InvarAt s) (hb : InBounds b s) : P.InvarAt (clamp ib s) := by
    refine ⟨fun x => ?_, fun c hc => ?_, assigns_clamp hu (.inr rfl) h.2.2⟩
    · by_cases hx : ∃ e ∈ ib, e.1 = x
      · obtain ⟨e, he, rfl⟩ := hx
        simp [(unread_spec hu he).2.1, Ty.mem]
      · rw [clamp_of_not_mem fun e he h => hx ⟨e, he, h⟩]; exact h.1 x
    · rw [holdsAt_clamp hu (by simp [hc])]; exact h.2.1 c hc
  refine ⟨?_, fun i hin => ?_, fun i hin => ?_⟩
  · by_cases h0 : 0 = n
    · subst h0
      simp only [ite_true]
      exact ⟨fun c (hc : c ∈ P.init) => (holdsAt_clamp hu (by simp [hc])).trans (hπ.1.1 c hc),
        assigns_clamp hu (.inl rfl) hπ.1.2⟩
    · simp only [h0, ↓reduceIte]; exact hπ.1
  · by_cases h : i = n
    · subst h
      simp only [ite_true]
      refine invarAt_bound (invar (hπ.2.1 _ hin) (hb _ hin)) fun x lo hi he => ?_
      rw [List.find?_append] at he
      cases hb' : b.find? (·.1 == x) with
      | some e' =>
        simp only [hb', Option.some_or, Option.some.injEq] at he
        subst he
        have hmem := List.mem_of_find?_eq_some hb'
        rw [clamp_of_not_mem fun _ he' h => (unread_spec hu he').2.2.1 _ hmem h.symm]
        exact hb _ hin _ hmem
      | none =>
        simp only [hb', Option.none_or] at he
        simp only [clamp, he]
        exact ⟨Int.le_refl _, (unread_spec hu (List.mem_of_find?_eq_some he)).1⟩
    · simp only [h, ↓reduceIte]
      exact invarAt_bound (hπ.2.1 i hin) (first_of_inBounds (hb i hin) (hi i (by omega)))
  · simp only [Nat.ne_of_lt hin, ↓reduceIte]
    by_cases h : i + 1 = n
    · subst h
      simp only [ite_true]
      exact ⟨fun c (hc : c ∈ P.trans) =>
          (holds_clamp_next hu (by simp [hc])).trans ((hπ.2.2 i hin).1 c hc),
        fun a ha hk => by
          rw [← a.expr_holds, holds_clamp_next hu (List.mem_append_right _
            (List.mem_filterMap.2 ⟨a, ha, by simp [hk]⟩)), a.expr_holds]
          exact (hπ.2.2 i hin).2 a ha hk⟩
    · simp only [h, ↓reduceIte]; exact hπ.2.2 i hin

/-- Every path of `P` stays within the bounds of an envelope whose region holds on the paths of
`P.bound (b ++ ib)`, and its steps start from inputs within `ib`. -/
private theorem bounds_of_envelope (h : P.Envelope b ib r) (hu : P.unread b ib r = true)
    (hr : (P.bound (b ++ ib)).Invariant r) {π : Nat → State} :
    ∀ {n}, P.FinitePath π n → (∀ i ≤ n, InBounds b (π i)) ∧ ∀ i < n, InBounds ib (π i)
  | 0, hπ => ⟨fun i hi => Nat.le_zero.1 hi ▸ h.1 _ hπ.1 (hπ.2.1 0 (Nat.le_refl 0)), nofun⟩
  | n + 1, hπ => by
    have hπn := hπ.prefix (Nat.le_succ n)
    obtain ⟨hb, hi⟩ := bounds_of_envelope h hu hr hπn
    have hrn := hr _ n (path_clamp hu hπn hb hi)
    simp only [ite_true] at hrn
    rw [holdsAt_clamp hu (by simp)] at hrn
    have step := h.2 _ _ (hπ.2.1 n (by omega)) (hb n (Nat.le_refl n)) hrn (hπ.2.1 (n + 1)
      (Nat.le_refl _)) (hπ.2.2 n (by omega))
    refine ⟨fun i hi' => ?_, fun i hi' => ?_⟩
    · rcases Nat.lt_or_eq_of_le hi' with hi' | rfl
      · exact hb i (by omega)
      · exact step.1
    · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi') with hi' | rfl
      · exact hi i hi'
      · exact step.2

private theorem correct_of_bounds (h : P.Envelope b ib r) (hu : P.unread b ib r = true)
    (hr : (P.bound (b ++ ib)).Invariant r)
    (hQ : ∀ p ∈ P.invarSpecs, (P.bound (b ++ ib)).Invariant p) (hl : (P.bound (b ++ ib)).LtlHolds) :
    P.Correct := by
  refine ⟨fun p hp π n hπ => ?_, fun φ hφ π hπ fair => hl φ hφ π ⟨hπ.1, fun i => ?_, hπ.2.2⟩ fair⟩
  · obtain ⟨hb, hi⟩ := bounds_of_envelope h hu hr hπ
    have := hQ p hp _ n (path_clamp hu hπ hb hi)
    simp only [ite_true] at this
    rwa [holdsAt_clamp hu (by simp [hp])] at this
  · obtain ⟨hb, hi⟩ := bounds_of_envelope h hu hr (hπ.finitePath (i + 1))
    exact invarAt_bound (hπ.2.1 i) (first_of_inBounds (hb i (by omega)) (hi i (by omega)))

/-- `P` is correct when the bounds `b` and `ib` cover its paths and `P.bound (b ++ ib)` is
correct. -/
theorem correct_of_bound (h : P.Bounded b ib) (hu : P.unread b ib (.const 1) = true)
    (hQ : (P.bound (b ++ ib)).Correct) : P.Correct :=
  correct_of_bounds h hu (fun _ _ _ => rfl) hQ.1 hQ.2

/-- `P` is correct when the bounds `b` and `ib` form an envelope of the region `r` and
`P.envelope b ib r`, which checks `r`, is correct. -/
theorem correct_of_envelope (h : P.Envelope b ib r) (hu : P.unread b ib r = true)
    (hQ : (P.envelope b ib r).Correct) : P.Correct :=
  correct_of_bounds h hu (hQ.1 r (by simp [envelope]))
    (fun p hp => hQ.1 p (List.mem_append_left _ hp)) hQ.2

end Program

end Smv
end MCHammer
