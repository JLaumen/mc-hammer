module

public import MCHammer.Smv.Reduce
public import MCHammer.Smv.Compose

@[expose] public section

/-!
# LTL specifications as invariants

`P.safety` checks every LTL specification `G a → G b` (`Ltl.guarded?`: also `G b`, `TRUE → G b`,
`¬ G a ∨ G b`, and conjunctions of `G`s on either side), with `a` and `b` without temporal
operators, as the invariant specification `m ∧ a → b` (`b` for `G b`). The monitor `m` is a new
Boolean name, true initially and then while `a` held; it reads `a` through a new name `h` with
`INVAR h ↔ a`, since `a` may read `next x` as the current `x`, which a transition would not. rIC3
decides invariants far faster than justice properties. The invariant specifications of `P.safety`
are those of `P` followed by one per such specification (`Program.guarded`), and its LTL
specifications are the others; `Program.correct_of_safety` proves `P` correct from `P.safety`.
A counterexample to such an invariant is a finite path, which `ModelCheck/System` completes to a
fair lasso and checks against `P`.

`P.fair` checks a lone LTL specification `F → ψ`, where `F` is a conjunction of `G F p` (also
`G F a ∨ G F b`, read as `G F (a ∨ b)`, the form of weak fairness), as `ψ` with each `p` a fairness
condition (`Ltl.premised?`, `Program.correct_of_fair`); `safety` ends with it.
-/

namespace MCHammer
namespace Smv

namespace Ltl

/-- `b` of a formula that holds exactly where `b` holds from then on: `G b`, and conjunctions of
such formulas. -/
def always? : Ltl → Option Expr
  | always (atom b) => some b
  | and l r => return .bin .and (← l.always?) (← r.always?)
  | _ => none

/-- `(a, b)` of a formula that holds when `G a → G b` does: `G b` (`a = none`), `TRUE → G b`,
`G a → G b`, and `¬ G a ∨ G b`, where `always?` reads `G a` and `G b`. -/
def guarded? : Ltl → Option (Option Expr × Expr)
  | implies (atom (.const 1)) r => return (none, ← r.always?)
  | implies l r | or (not l) r => return (some (← l.always?), ← r.always?)
  | φ => return (none, ← φ.always?)

variable {π : Nat → State}

private theorem always?_spec {φ : Ltl} {b : Expr} (h : φ.always? = some b) :
    (∀ k, φ.Holds π k ↔ ∀ j, k ≤ j → b.holdsAt (π j) = true) ∧ ∀ n ∈ b.names, n ∈ φ.names := by
  fun_induction always? generalizing b with
  | case1 => cases h; exact ⟨fun _ => Iff.rfl, fun _ h => h⟩
  | case2 l r ihl ihr =>
    simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨x, hx, y, hy, rfl⟩ := h
    have hl := ihl hx
    have hr := ihr hy
    refine ⟨fun k => ?_, fun n hn => ?_⟩
    · simp only [Holds, hl.1, hr.1, Expr.holds, Expr.eval, BinOp.eval, truth_ofBool,
        Bool.and_eq_true, imp_and, forall_and]
    · simp only [Expr.names, List.mem_append, names] at hn ⊢
      exact hn.imp (hl.2 n) (hr.2 n)
  | case3 => cases h

/-- A formula `guarded?` reads holds when `G a → G b` does, and `a`, `b` read its names. -/
theorem guarded?_spec {φ : Ltl} {a : Option Expr} {b : Expr} (h : φ.guarded? = some (a, b)) :
    (((∀ k, ∀ e ∈ a, e.holdsAt (π k) = true) → ∀ k, b.holdsAt (π k) = true) → φ.Holds π 0) ∧
      (∀ n ∈ b.names, n ∈ φ.names) ∧ ∀ e ∈ a, ∀ n ∈ e.names, n ∈ φ.names := by
  unfold guarded? at h
  split at h <;>
    simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at h
  · obtain ⟨y, hy, rfl, rfl⟩ := h
    have hb := always?_spec (π := π) hy
    exact ⟨fun g _ => (hb.1 0).2 fun j _ => g (by simp) j,
      fun n hn => List.mem_append_right _ (hb.2 n hn), nofun⟩
  · obtain ⟨x, hx, y, hy, rfl, rfl⟩ := h
    have ha := always?_spec (π := π) hx
    have hb := always?_spec (π := π) hy
    refine ⟨fun g hl => (hb.1 0).2 fun j _ => g (fun k e he => ?_) j,
      fun n hn => List.mem_append_right _ (hb.2 n hn),
      fun e he n hn => by cases he; exact List.mem_append_left _ (ha.2 n hn)⟩
    cases he; exact (ha.1 0).1 hl k (Nat.zero_le k)
  · obtain ⟨x, hx, y, hy, rfl, rfl⟩ := h
    have ha := always?_spec (π := π) hx
    have hb := always?_spec (π := π) hy
    refine ⟨fun g => (Classical.em _).symm.imp_right fun hl => (hb.1 0).2 fun j _ =>
        g (fun k e he => ?_) j,
      fun n hn => List.mem_append_right _ (hb.2 n hn),
      fun e he n hn => by cases he; exact List.mem_append_left _ (ha.2 n hn)⟩
    cases he; exact (ha.1 0).1 hl k (Nat.zero_le k)
  · obtain ⟨y, hy, rfl, rfl⟩ := h
    have hb := always?_spec (π := π) hy
    exact ⟨fun g => (hb.1 0).2 fun j _ => g (by simp) j, hb.2, nofun⟩

/-- `p` of a formula that holds only where `p` holds infinitely often: `G F p`, and `G F a ∨ G F b`
as `a ∨ b`. -/
def recurrent? : Ltl → Option Expr
  | always (eventually (atom p)) => some p
  | or l r => return .bin .or (← l.recurrent?) (← r.recurrent?)
  | _ => none

/-- The conditions of a conjunction of formulas that `recurrent?` reads. -/
def recurrents? : Ltl → Option (List Expr)
  | and l r => return (← l.recurrents?) ++ (← r.recurrents?)
  | φ => return [← φ.recurrent?]

/-- `(ps, ψ)` of `F → ψ` where `recurrents?` reads `ps` of `F`. -/
def premised? : Ltl → Option (List Expr × Ltl)
  | implies l r => return (← l.recurrents?, r)
  | _ => none

private theorem recurrent?_spec {φ : Ltl} {p : Expr} (h : φ.recurrent? = some p)
    (hφ : φ.Holds π 0) : ∀ k, ∃ j, k ≤ j ∧ p.holdsAt (π j) = true := by
  fun_induction recurrent? generalizing p with
  | case1 => cases h; exact fun k => hφ k (Nat.zero_le k)
  | case2 l r ihl ihr =>
    simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    intro k
    obtain ⟨j, hj, hp⟩ | ⟨j, hj, hp⟩ := hφ.imp (ihl ha · k) (ihr hb · k) <;>
      exact ⟨j, hj, by simp_all [Expr.holds, Expr.eval, BinOp.eval]⟩
  | case3 => cases h

private theorem recurrents?_spec {φ : Ltl} {ps : List Expr} (h : φ.recurrents? = some ps)
    (hφ : φ.Holds π 0) : ∀ p ∈ ps, ∀ k, ∃ j, k ≤ j ∧ p.holdsAt (π j) = true := by
  fun_induction recurrents? generalizing ps <;>
    simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
  · next ihl ihr =>
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    simpa [or_imp, forall_and] using ⟨ihl ha hφ.1, ihr hb hφ.2⟩
  · obtain ⟨p, hp, rfl⟩ := h
    simpa using recurrent?_spec hp hφ

/-- A formula `premised?` reads holds when its conclusion does wherever its conditions hold
infinitely often. -/
theorem premised?_spec {φ ψ : Ltl} {ps : List Expr} (h : φ.premised? = some (ps, ψ))
    (hψ : (∀ p ∈ ps, ∀ k, ∃ j, k ≤ j ∧ p.holdsAt (π j) = true) → ψ.Holds π 0) :
    φ.Holds π 0 := by
  unfold premised? at h
  split at h
  · simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨qs, hq, rfl, rfl⟩ := h
    exact fun hl => hψ (recurrents?_spec hq hl)
  · cases h

end Ltl

namespace Program

variable (P : Program)

/-- The LTL specifications that `safety` checks as invariants: their indices, `a`, and `b`. -/
def guarded : List (Nat × Option Expr × Expr) :=
  P.ltlSpecs.zipIdx.filterMap fun (φ, j) => φ.guarded?.map (j, ·)

/-- A name after every name of `P`. -/
def fresh : Nat := P.names.foldl max 0 + 1

/-- The name `h` of each monitor with its `a`; the monitor `m` is `h + 1`. -/
def monitors : List (Nat × Expr) :=
  let f := P.lower.fresh
  P.guarded.filterMap fun (j, a, _) => a.map (f + 2 * j, ·)

/-- `P.lower` with the monitors and the invariants of `safety`. -/
def monitored : Program :=
  let Q := P.lower
  let f := Q.fresh
  { Q with
    init := Q.init ++ P.monitors.map fun (h, _) => .bin .eq (.var (h + 1)) (.const 1)
    invar := Q.invar ++ P.monitors.map fun (h, a) => .bin .iff (.var h) a
    trans := Q.trans ++ P.monitors.map fun (h, _) =>
      .bin .eq (.next (h + 1)) (.bin .and (.var (h + 1)) (.var h))
    invarSpecs := Q.invarSpecs ++ P.guarded.map fun (j, a, b) => match a with
      | some a => .bin .implies (.bin .and (.var (f + 2 * j + 1)) a) b
      | none => b
    ltlSpecs := P.ltlSpecs.filter (·.guarded?.isNone) }

/-- `P` with its one LTL specification `F → ψ` (`Ltl.premised?`) checked as `ψ` under the fairness
conditions of `F` (`Program.correct_of_fair`); `P` if it has another kind or number of them. -/
def fair : Program :=
  if let [φ] := P.ltlSpecs then
    if let some (ps, ψ) := φ.premised? then { P with fairness := P.fairness ++ ps, ltlSpecs := [ψ] }
    else P
  else P

/-- The program that checks the LTL specifications `G a → G b` as invariants, then `fair`: `P` if
it has none, and otherwise `P.lower` with a monitor `m` (name `fresh + 2 j + 1` for specification
`j`, with `h` at `fresh + 2 j`) per `a` and the invariants (`Program.correct_of_safety`). -/
def safety : Program :=
  (if P.guarded.isEmpty then P else P.monitored).fair

variable {P}

private theorem lt_fresh {n : Nat} (h : n ∈ P.names) : n < P.fresh := by
  suffices ∀ (l : List Name) (i : Nat), (n ∈ l ∨ n ≤ i) → n ≤ l.foldl max i from
    Nat.lt_succ_of_le (this _ 0 (.inl h))
  intro l; induction l <;> grind

private theorem mem_guarded {j : Nat} {a : Option Expr} {b : Expr} :
    (j, a, b) ∈ P.guarded ↔ (P.ltlSpecs[j]?).bind Ltl.guarded? = some (a, b) := by
  simp only [guarded, List.mem_filterMap, Option.map_eq_some_iff, Prod.exists,
    List.mem_zipIdx_iff_getElem?, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨φ, i, hφ, x, y, hg, h⟩
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨φ, hφ, hg⟩
  · rintro ⟨φ, hφ, hg⟩
    exact ⟨φ, j, hφ, a, b, hg, rfl⟩

/-- `π` with the values of the monitors of `P.safety`: `h` is `a` now, `m` is `a` before now. -/
private def monitor (π : Nat → State) (k : Nat) : State := fun (x : Nat) =>
  let N := P.lower.fresh
  if x < N then π k x else
  match (P.ltlSpecs[(x - N) / 2]?).bind Ltl.guarded? with
  | some (some a, _) =>
      if (x - N) % 2 = 0 then ofBool (a.holdsAt (π k))
      else ofBool ((List.range k).all fun i => a.holdsAt (π i))
  | _ => 0

variable {π : Nat → State}

private theorem monitor_congr {e : Expr} (h : ∀ n ∈ e.names, n ∈ P.lower.names) (k k' : Nat) :
    e.eval (P.monitor π k) (P.monitor π k') = e.eval (π k) (π k') :=
  e.eval_congr fun n hn => by simp [monitor, lt_fresh (h n hn)]

private theorem monitor_holdsAt {e : Expr} (h : ∀ n ∈ e.names, n ∈ P.lower.names) (k : Nat) :
    e.holdsAt (P.monitor π k) = e.holdsAt (π k) := by
  simp only [Expr.holdsAt, Expr.holds, monitor_congr h]

private theorem names_lower {e : Expr}
    (m : e ∈ P.lower.init ++ P.lower.invar ++ P.lower.trans ++ P.lower.fairness ++
      P.lower.invarSpecs) : ∀ n ∈ e.names, n ∈ P.lower.names :=
  names_of_expr m

private theorem names_guarded {j : Nat} {a b : Expr} (h : (j, some a, b) ∈ P.guarded) :
    ∀ n ∈ a.names, n ∈ P.lower.names := by
  obtain ⟨φ, hφ, hg⟩ := Option.bind_eq_some_iff.mp (mem_guarded.mp h)
  exact fun n hn => names_of_ltl (P := P.lower) (List.mem_of_getElem? hφ) n
    ((Ltl.guarded?_spec (π := fun _ => default) hg).2.2 a rfl n hn)

private theorem monitor_h {j : Nat} {a b : Expr} (h : (j, some a, b) ∈ P.guarded) (k : Nat) :
    P.monitor π k (P.lower.fresh + 2 * j) = ofBool (a.holdsAt (π k)) := by
  have hg := mem_guarded.mp h
  simp only [monitor, show (P.lower.fresh + 2 * j - P.lower.fresh) / 2 = j by omega, hg,
    show ¬ P.lower.fresh + 2 * j < P.lower.fresh by omega, ↓reduceIte]
  simp

private theorem monitor_m {j : Nat} {a b : Expr} (h : (j, some a, b) ∈ P.guarded) (k : Nat) :
    P.monitor π k (P.lower.fresh + 2 * j + 1) =
      ofBool ((List.range k).all fun i => a.holdsAt (π i)) := by
  have hg := mem_guarded.mp h
  simp only [monitor, show (P.lower.fresh + 2 * j + 1 - P.lower.fresh) / 2 = j by omega, hg]
  simp only [show ¬ P.lower.fresh + 2 * j + 1 < P.lower.fresh by omega, ↓reduceIte]
  rw [ite_eq_right (by omega)]

private theorem mem_monitors {x : Nat × Expr} :
    x ∈ P.monitors ↔
      ∃ j b, (j, some x.2, b) ∈ P.guarded ∧ x.1 = P.lower.fresh + 2 * j := by
  simp only [monitors, List.mem_filterMap, Option.map_eq_some_iff, Prod.exists]
  constructor
  · rintro ⟨j, a, b, hm, e, rfl, rfl⟩; exact ⟨j, b, hm, rfl⟩
  · rintro ⟨j, b, hm, hx⟩; exact ⟨j, some x.2, b, hm, x.2, rfl, Prod.ext hx.symm rfl⟩

/-- A name that `P` does not declare is Boolean. -/
private theorem typeOf_of_fresh {x : Nat} (hx : P.lower.fresh ≤ x) : P.typeOf x = .bool := by
  have : (P.vars ++ P.ivars).lookup x = none := by
    rw [List.lookup_eq_none_iff]
    intro p hp
    have hn : p.1 ∈ P.lower.names := List.mem_eraseDups.mpr (List.mem_append_left _
      (List.mem_append_left _ (List.mem_map.mpr ⟨p, hp, rfl⟩)))
    have := lt_fresh hn
    simp only [bne_iff_ne, ne_eq]
    omega
  simp [typeOf, this]

private theorem ofBool_mem (b : Bool) : Ty.bool.mem (ofBool b) = true := by
  cases b <;> rfl

private theorem initialAt_monitored (hs : P.lower.InitialAt (π 0)) :
    P.monitored.InitialAt (P.monitor π 0) := by
  refine ⟨fun e he => ?_, fun _ ha => absurd ha (by simp [monitored, lower])⟩
  rcases List.mem_append.mp he with he | he
  · rw [monitor_holdsAt (names_lower (by simp [he]))]; exact hs.1 e he
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
    obtain ⟨j, b, hm, h1⟩ := mem_monitors.mp hx
    simp [Expr.holds, Expr.eval, BinOp.eval, h1, monitor_m hm, ofBool]

private theorem invarAt_monitored {k : Nat} (hs : P.lower.InvarAt (π k)) :
    P.monitored.InvarAt (P.monitor π k) := by
  refine ⟨fun x => ?_, fun e he => ?_, fun _ ha => absurd ha (by simp [monitored, lower])⟩
  · by_cases hx : x < P.lower.fresh
    · rw [show P.monitored.typeOf x = P.lower.typeOf x from rfl]
      simp only [monitor, hx, ↓reduceIte]
      exact hs.1 x
    · rw [show P.monitored.typeOf x = P.typeOf x from rfl,
        typeOf_of_fresh (Nat.le_of_not_lt hx)]
      simp only [monitor, hx, ↓reduceIte]
      split
      · split <;> exact ofBool_mem _
      · rfl
  · rcases List.mem_append.mp he with he | he
    · rw [monitor_holdsAt (names_lower (by simp [he]))]; exact hs.2.1 e he
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
      obtain ⟨j, b, hm, h1⟩ := mem_monitors.mp hx
      simp only [Expr.holdsAt, Expr.holds, Expr.eval, BinOp.eval, h1, monitor_h hm]
      rw [monitor_congr (names_guarded hm)]
      cases Expr.holdsAt (π k) x.2 <;> simp_all

private theorem transAt_monitored {k : Nat} (hs : P.lower.TransAt (π k) (π (k + 1))) :
    P.monitored.TransAt (P.monitor π k) (P.monitor π (k + 1)) := by
  refine ⟨fun e he => ?_, fun _ ha => absurd ha (by simp [monitored, lower])⟩
  rcases List.mem_append.mp he with he | he
  · rw [Expr.holds, monitor_congr (names_lower (by simp [he]))]; exact hs.1 e he
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
    obtain ⟨j, b, hm, h1⟩ := mem_monitors.mp hx
    simp [Expr.holds, Expr.eval, BinOp.eval, h1, monitor_h hm, monitor_m hm, List.range_succ]

theorem correct_of_fair (h : P.fair.Correct) : P.Correct := by
  unfold fair at h
  split at h
  · next φ hφ =>
    split at h
    · next ps ψ hp =>
      refine ⟨h.1, fun φ' m π hπ fair => ?_⟩
      obtain rfl := List.mem_singleton.1 (hφ ▸ m)
      exact Ltl.premised?_spec hp fun hps => h.2 ψ (List.mem_singleton_self _) π hπ fun e he =>
        (List.mem_append.1 he).elim (fair e) (hps e)
    · exact h
  · exact h

theorem correct_of_safety (h : P.safety.Correct) : P.Correct := by
  unfold safety at h
  replace h := correct_of_fair h
  split at h
  · exact h
  have finite {π n} (hπ : P.FinitePath π n) : P.monitored.FinitePath (P.monitor π) n :=
    have hπ := hπ.lower
    ⟨initialAt_monitored hπ.1, fun i hi => invarAt_monitored (hπ.2.1 i hi),
      fun i hi => transAt_monitored (hπ.2.2 i hi)⟩
  refine ⟨fun p hp π n hπ => ?_, fun φ hφ π hπ fair => ?_⟩
  · have := h.1 p (List.mem_append_left _ hp) _ n (finite hπ)
    rwa [monitor_holdsAt (names_lower (by simp [lower, hp]))] at this
  · obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hφ
    have hnames := names_of_ltl (P := P.lower) hφ
    cases hg : φ.guarded? with
    | none =>
      have path : P.monitored.InfinitePath (P.monitor π) :=
        have hπ := hπ.lower
        ⟨initialAt_monitored hπ.1, fun i => invarAt_monitored (hπ.2.1 i),
          fun i => transAt_monitored (hπ.2.2 i)⟩
      have := h.2 φ (List.mem_filter.mpr ⟨hφ, by simp [hg]⟩) _ path fun e he k => by
        obtain ⟨i, hi, hk⟩ := fair e he k
        exact ⟨i, hi, by
          rwa [monitor_holdsAt (P := P)
            (names_lower (List.mem_append_left _ (List.mem_append_right _ he)))]⟩
      exact (φ.holds_congr (fun k n hn => by simp [monitor, lt_fresh (hnames n hn)]) 0).mp this
    | some ab =>
      obtain ⟨a, b⟩ := ab
      have hm : (j, a, b) ∈ P.guarded := mem_guarded.mpr (by simp [hj, hg])
      refine (Ltl.guarded?_spec hg).1 fun ha k => ?_
      have hb := h.1 _ (List.mem_append_right _ (List.mem_map.mpr ⟨_, hm, rfl⟩)) _ k
        (finite (hπ.finitePath k))
      have hbn : ∀ n ∈ b.names, n ∈ P.lower.names :=
        fun n hn => hnames n ((Ltl.guarded?_spec (π := π) hg).2.1 n hn)
      cases a with
      | none => rwa [monitor_holdsAt hbn] at hb
      | some a =>
        have hai : ∀ i, truth (a.eval (π i) (π i)) = true := fun i => ha i a rfl
        simp only [Expr.holdsAt, Expr.holds, Expr.eval, BinOp.eval, monitor_m hm,
          monitor_congr (names_guarded hm), monitor_congr hbn] at hb
        simpa [Expr.holdsAt, Expr.holds, hai] using hb

end Program

end Smv
end MCHammer
