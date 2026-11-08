module

public import MCHammer.Smv.Simplify

@[expose] public section

/-!
# Reductions before the translation

`P.reduced` is the program whose constraints `toAiger P` translates. It turns every assignment
into the constraint that its variable is one of the values of its right side (`Program.lower`,
`Choice.member`); checks the antecedent `G a` shared by every LTL specification as `INVAR a`
(`Program.assume`); leaves definitions without a value where a constraint `x != c` or another
definition rules the next state out (`Program.prune`); and renumbers the values of a name whose
definition is a table grouped by it, so that values with alike rows get adjacent codes
(`Program.recoding?`). The reductions keep the paths, up to the renumbering
(`Program.correct_of_reduced`).
-/

namespace MCHammer
namespace Smv

/-! ## Bounds of types -/

/-- `lo, lo + 1, …, lo + n - 1`. -/
def intRange (lo : Int) : Nat → List Int
  | 0 => []
  | n + 1 => lo :: intRange (lo + 1) n

/-- The values of an enumeration are `lo, lo + 1, …` in this order. -/
def contiguous (values : List Int) : Bool :=
  values == intRange (values.headD 0) values.length

/-- The smallest and largest value of a type. -/
def Ty.bounds : Ty → Int × Int
  | .bool => (0, 1)
  | .range lo hi => (lo, hi)
  | .enum values =>
      if contiguous values then (values.headD 0, values.headD 0 + values.length - 1)
      else (values.min?.getD 0, values.max?.getD 0)
  | .integer => (0, 0)

private theorem mem_intRange {v lo : Int} {n : Nat} : v ∈ intRange lo n ↔ lo ≤ v ∧ v < lo + n := by
  induction n generalizing lo <;> simp [intRange, *] <;> omega

theorem mem_of_contiguous {values : List Int} (h : contiguous values = true) (u : Int) :
    u ∈ values ↔ values.headD 0 ≤ u ∧ u < values.headD 0 + values.length := by
  conv => lhs; rw [show values = intRange (values.headD 0) values.length by
    simpa [contiguous] using h]
  exact mem_intRange

/-- The values of a type other than `integer` lie between its bounds. -/
theorem Ty.bounds_of_mem {t : Ty} {v : Int} (hi : t ≠ .integer) (h : t.mem v = true) :
    t.bounds.1 ≤ v ∧ v ≤ t.bounds.2 := by
  cases t with
  | integer => exact absurd rfl hi
  | bool | range => simp [Ty.mem, Ty.bounds] at h ⊢; omega
  | enum values =>
      simp only [Ty.mem, List.contains_iff_mem] at h
      simp only [Ty.bounds]
      split
      · next hc => have := (mem_of_contiguous hc v).mp h; omega
      · obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (List.isSome_min?_of_mem h)
        obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (List.isSome_max?_of_mem h)
        simp only [ha, hb, Option.getD_some]
        exact ⟨(List.min?_eq_some_iff.1 ha).2 v h, (List.max?_eq_some_iff.1 hb).2 v h⟩

/-! ## Assignments as constraints -/

/-- `target` is one of the values `choices`. The empty set is
`target < target`, which is false and keeps `target` among the names the
constraint mentions. -/
def setMember (target : Expr) : List Expr → Expr
  | [] => .bin .lt target target
  | [e] => .bin .eq target e
  | e :: es => .bin .or (.bin .eq target e) (setMember target es)

/-- `target` is one of the values of a right side. -/
def Choice.member (target : Expr) : Choice → Expr
  | expr e => .bin .eq target e
  | set choices => setMember target choices
  | ite cond thenChoice elseChoice =>
      .ite cond (thenChoice.member target) (elseChoice.member target)

/-- The constraint expressed by an assignment. -/
def Assign.expr (assign : Assign) : Expr :=
  assign.rhs.member (match assign.kind with
    | .next => .next assign.var
    | _ => .var assign.var)

namespace Program

variable (P : Program)

/-- The constraints of the assignments of one kind. -/
def assignExprs (kind : AssignKind) : List Expr :=
  P.assigns.filterMap fun assign => if assign.kind = kind then some assign.expr else none

/-- The program with its assignments turned into constraints, which has the
same paths (`Program.FinitePath.lower`). -/
def lower : Program :=
  { P with
    assigns := []
    init := P.init ++ P.assignExprs .init
    invar := P.invar ++ P.assignExprs .invar
    trans := P.trans ++ P.assignExprs .next }

end Program

private theorem setMember_holds (s t : State) (target : Expr) (choices : List Expr) :
    (setMember target choices).holds s t =
      choices.any fun e => decide (target.eval s t = e.eval s t) := by
  fun_induction setMember <;> simp_all [Expr.holds, Expr.eval, BinOp.eval]

private theorem Choice.member_holds (s t : State) (target : Expr) (c : Choice) :
    (c.member target).holds s t = c.has s t (target.eval s t) := by
  induction c with
  | expr => simp [member, has, Expr.holds, Expr.eval, BinOp.eval]
  | set => exact setMember_holds s t target _
  | ite => simp only [member, has, Expr.holds, Expr.eval] at *; split <;> assumption

/-- An assignment holds exactly where its constraint does. -/
theorem Assign.expr_holds (a : Assign) (s t : State) : a.expr.holds s t = a.holds s t := by
  simp only [Assign.expr, Choice.member_holds, Assign.holds]
  cases a.kind <;> rfl

namespace Program

variable {P : Program}

private theorem assignExprs_holds {kind : AssignKind} {s t : State}
    (h : ∀ a ∈ P.assigns, a.kind = kind → a.holds s t = true) :
    ∀ e ∈ P.assignExprs kind, e.holds s t = true := by
  intro e he
  simp only [assignExprs, List.mem_filterMap, Option.ite_none_right_eq_some,
    Option.some.injEq] at he
  obtain ⟨a, ha, hk, rfl⟩ := he
  rw [a.expr_holds, h a ha hk]

private theorem initialAt_lower {s : State} (h : P.InitialAt s) : P.lower.InitialAt s :=
  ⟨fun e he => (List.mem_append.mp he).elim (h.1 e) (assignExprs_holds h.2 e), nofun⟩

private theorem invarAt_lower {s : State} (h : P.InvarAt s) : P.lower.InvarAt s :=
  ⟨h.1, fun e he => (List.mem_append.mp he).elim (h.2.1 e) (assignExprs_holds h.2.2 e), nofun⟩

private theorem transAt_lower {s t : State} (h : P.TransAt s t) : P.lower.TransAt s t :=
  ⟨fun e he => (List.mem_append.mp he).elim (h.1 e) (assignExprs_holds h.2 e), nofun⟩

/-- Every path of a program is a path of the program with its assignments as constraints. -/
theorem FinitePath.lower {π : Nat → State} {n : Nat} (h : P.FinitePath π n) :
    P.lower.FinitePath π n :=
  ⟨initialAt_lower h.1, fun i hi => invarAt_lower (h.2.1 i hi),
    fun i hi => transAt_lower (h.2.2 i hi)⟩

theorem InfinitePath.lower {π : Nat → State} (h : P.InfinitePath π) : P.lower.InfinitePath π :=
  ⟨initialAt_lower h.1, fun i => invarAt_lower (h.2.1 i), fun i => transAt_lower (h.2.2 i)⟩

private theorem correct_of_lower (h : P.lower.Correct) : P.Correct :=
  ⟨fun p m π n path => h.1 p m π n path.lower, fun φ m π path fair => h.2 φ m π path.lower fair⟩

end Program

/-! ## Constraints that paths imply -/

/-- The LTL formula is `G a → ψ`. -/
def Ltl.assumes (a : Expr) : Ltl → Bool
  | .implies (.always (.atom b)) _ => @decide _ (b.fastDecEq a)
  | _ => false

/-- `ψ` of `G a → ψ`. -/
def Ltl.consequent : Ltl → Ltl
  | .implies _ ψ => ψ
  | φ => φ

/-- The condition `a` when every LTL specification is `G a → ψ` and there is no invariant
specification. -/
def Program.assumption? (P : Program) : Option Expr :=
  match P.ltlSpecs with
  | .implies (.always (.atom a)) _ :: _ =>
      if P.invarSpecs.isEmpty && P.ltlSpecs.all (·.assumes a) then some a else none
  | _ => none

/-- The program that checks every LTL specification `G a → ψ` as `ψ` under `INVAR a`
(`assumption?`): the paths on which `a` always holds are the paths with `INVAR a`
(`Program.correct_of_assume`). This saves a guess and a latch per specification and makes `a` a
constraint of every state, which `prune` uses. -/
def Program.assume (P : Program) : Program :=
  match P.assumption? with
  | some a => { P with invar := P.invar ++ [a], ltlSpecs := P.ltlSpecs.map Ltl.consequent }
  | none => P

/-- `(x, c)` for the constraint `x != c`. -/
def Expr.excluded? : Expr → Option (Name × Int)
  | .un .not (.bin .eq (.var x) (.const c)) => some (x, c)
  | _ => none

/-- A definition whose leaves `next x = c` with `(x, c)` in `ex` have no value. -/
def Expr.prune (ex : List (Name × Int)) : Expr → Expr
  | .ite c t e => .ite c (t.prune ex) (e.prune ex)
  | .bin .eq (.next x) (.const c) =>
      if ex.contains (x, c) then .bin .lt (.next x) (.next x) else .bin .eq (.next x) (.const c)
  | e => e

/-- The definition `d` of `x` without a value wherever the constraint `g`, whose conditions are
those of `d` down to there, has none. -/
def Expr.joint (x : Name) : Expr → Expr → Expr
  | .ite c t e, .ite c' t' e' =>
      if @decide _ (c.fastDecEq c') then .ite c' (joint x t t') (joint x e e') else .ite c' t' e'
  | g, d => if g.noValue then .bin .lt (.next x) (.next x) else d

/-- The program whose definitions have no value where the next state violates a constraint
`x != c` (`Expr.prune`) or another transition constraint has none (`Expr.joint`), which has the
same paths (`Program.correct_of_prune`). With `INVAR output != error` from `assume`, this drops the
transitions to the error output of RERS programs, most of their transition tables. -/
def Program.prune (P : Program) : Program :=
  let ex := P.invar.filterMap Expr.excluded?
  if ex.isEmpty then P else
  let ts := P.trans.map (·.prune ex)
  { P with trans := ts.map fun d => match d.defTarget? with
      | some x => ts.foldl (fun d g => g.joint x d) d
      | none => d }

private theorem Ltl.eq_of_assumes {a : Expr} {φ : Ltl} (h : φ.assumes a = true) :
    φ = .implies (.always (.atom a)) φ.consequent := by
  unfold assumes at h
  split at h
  · next b ψ => rw [@decide_eq_true_iff _ (b.fastDecEq a)] at h; subst h; rfl
  · cases h

private theorem Expr.holds_ite {s t : State} {c a b : Expr} :
    (Expr.ite c a b).holds s t = if truth (c.eval s t) then a.holds s t else b.holds s t := by
  simp only [holds, eval]; split <;> rfl

private theorem Expr.eval_prune {ex : List (Name × Int)} {s t : State}
    (h : ∀ p ∈ ex, t p.1 ≠ p.2) (d : Expr) : (d.prune ex).eval s t = d.eval s t := by
  fun_induction prune ex d with
  | case1 => simp only [eval, *]
  | case2 x c hm => simp [eval, BinOp.eval, h (x, c) (by simpa using hm)]
  | _ => rfl

private theorem Expr.holds_of_noValue {e : Expr} (h : e.noValue = true) (s t : State) :
    e.holds s t = false := by
  unfold noValue at h
  split at h
  · next heq =>
    rcases leaf?_eq_some heq with ⟨v, -, hv⟩ | ⟨rfl, -⟩
    · cases hv
    · simp [holds, eval, BinOp.eval]
  · cases h

private theorem Expr.holds_joint {x : Name} {s t : State} {g : Expr} (d : Expr)
    (hg : g.holds s t = true) : (g.joint x d).holds s t = d.holds s t := by
  fun_induction joint x g d with
  | case1 c a b c' a' b' hc iha ihb =>
      rw [@decide_eq_true_iff _ (c.fastDecEq c')] at hc
      subst hc
      simp only [holds_ite] at hg ⊢
      split <;> simp_all
  | case3 => rw [holds_of_noValue (by assumption)] at hg; cases hg
  | _ => rfl

namespace Program

variable {P : Program}

private theorem correct_of_assume (h : P.assume.Correct) : P.Correct := by
  unfold assume at h
  split at h
  · next a ha =>
    unfold assumption? at ha
    split at ha
    · split at ha
      · next hc =>
        cases ha
        simp only [Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true] at hc
        refine ⟨fun p m => by simp [hc.1] at m, fun φ m π path fair => ?_⟩
        rw [Ltl.eq_of_assumes (hc.2 φ m)]
        intro always
        exact h.2 _ (List.mem_map_of_mem m) π ⟨path.1, fun i => ⟨(path.2.1 i).1, fun e he => by
            rcases List.mem_append.mp he with he | he
            · exact (path.2.1 i).2.1 e he
            · rw [List.mem_singleton.mp he]; exact always i (Nat.zero_le i),
          (path.2.1 i).2.2⟩, path.2.2⟩ fair
      · cases ha
    · cases ha
  · exact h

/-- A program with the transition constraints `trans` instead of those of `P`, which hold on every
step of a path of `P`, is correct only if `P` is. -/
private theorem correct_of_trans (trans : List Expr)
    (ht : ∀ s t, P.InvarAt t → P.TransAt s t → ∀ e ∈ trans, e.holds s t = true)
    (h : { P with trans }.Correct) : P.Correct := by
  have step : ∀ s t, P.InvarAt t → P.TransAt s t → ({ P with trans } : Program).TransAt s t :=
    fun s t hi hs => ⟨ht s t hi hs, hs.2⟩
  exact ⟨fun p m π n path => h.1 p m π n ⟨path.1, path.2.1, fun i hi =>
      step _ _ (path.2.1 (i + 1) hi) (path.2.2 i hi)⟩,
    fun φ m π path fair => h.2 φ m π
      ⟨path.1, path.2.1, fun i => step _ _ (path.2.1 (i + 1)) (path.2.2 i)⟩ fair⟩

private theorem correct_of_prune (h : P.prune.Correct) : P.Correct := by
  unfold prune at h
  dsimp only at h
  split at h
  · exact h
  · refine correct_of_trans _ (fun s t hi hs => ?_) h
    have hex : ∀ p ∈ P.invar.filterMap Expr.excluded?, t p.1 ≠ p.2 := by
      intro p hp
      obtain ⟨e, he, hp⟩ := List.mem_filterMap.mp hp
      unfold Expr.excluded? at hp
      split at hp
      · cases hp
        have := hi.2.1 _ he
        simp [Expr.holdsAt, Expr.holds, Expr.eval, UnOp.eval, BinOp.eval] at this
        exact of_decide_eq_false this
      · cases hp
    have hts : ∀ g ∈ P.trans.map (·.prune (P.invar.filterMap Expr.excluded?)),
        g.holds s t = true := by
      intro g hg
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hg
      simp only [Expr.holds, Expr.eval_prune hex]
      exact hs.1 d hd
    have fold (x : Name) (l : List Expr) (hl : ∀ g ∈ l, g.holds s t = true) (d : Expr)
        (hd : d.holds s t = true) : (l.foldl (fun d g => g.joint x d) d).holds s t = true := by
      induction l generalizing d with
      | nil => exact hd
      | cons g l ih =>
          exact ih (fun g' m => hl g' (List.mem_cons_of_mem _ m)) _
            (by rw [Expr.holds_joint d (hl g List.mem_cons_self)]; exact hd)
    intro e he
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp he
    split
    · exact fold _ _ hts d (hts d hd)
    · exact hts d hd

end Program

/-- A renumbering of the values `lo + i`, `i < n`, of a name `x`, where `n` is the size of
`perm`: `lo + i` becomes `lo + perm[i]`, and every other value stays. -/
structure Recoding where
  x : Name
  lo : Int
  perm : Array Nat

namespace Recoding

variable (r : Recoding)

/-- The new value of `v`. -/
def map (v : Int) : Int :=
  if r.lo ≤ v then
    match r.perm[(v - r.lo).toNat]? with
    | some c => r.lo + c
    | none => v
  else v

/-- The state with the new value of `x`. -/
def state (s : State) : State := fun y => if y = r.x then r.map (s y) else s y

/-- `e` does not read `x`; shared subexpressions are visited once. -/
def free (e : Expr) : Bool := (e.foldSeen namesLeaf (fun ok y => ok && y != r.x) (true, ∅)).1

/-- `e` with its constants renumbered, if it reads `x` only as `x = c`, `next x = c`,
`next x = x`, or `next x < next x`. -/
def atom (e : Expr) : Option Expr :=
  match e with
  | .bin .eq (.var y) (.const c) =>
      some (if y = r.x then .bin .eq (.var y) (.const (r.map c)) else e)
  | .bin .eq (.next y) (.const c) =>
      some (if y = r.x then .bin .eq (.next y) (.const (r.map c)) else e)
  | .bin .eq (.next y) (.var z) | .bin .lt (.next y) (.next z) =>
      if decide (y = r.x) == decide (z = r.x) then some e else none
  | _ => if r.free e then some e else none

/-- `atom` on the conditions and leaves of the `ite`s of a definition. -/
def expr : Expr → Option Expr
  | .ite c t e => do return .ite (← r.atom c) (← expr t) (← expr e)
  | e => r.atom e

/-- `P` renumbered: the `init` and `invar` constraints that `atom` renumbers and the `trans`
constraints that `expr` does. -/
def program (P : Program) : Program :=
  { P with init := P.init.filterMap r.atom, invar := P.invar.filterMap r.atom,
           trans := P.trans.filterMap r.expr }

/-- `perm` is a permutation of the `lo + i` that are values of `x`, `x` has no assignment, and no
specification or fairness condition reads it. -/
def valid (P : Program) : Bool :=
  r.perm.toList.mergeSort == List.range r.perm.size &&
    (List.range r.perm.size).all (fun i => (P.typeOf r.x).mem (r.lo + i)) && P.assigns.isEmpty &&
    (P.fairness ++ P.invarSpecs).all r.free &&
    P.ltlSpecs.all fun φ => (φ.foldSeen (fun ok y => ok && y != r.x) (true, ∅)).1

variable {r}

private theorem map_of_lt {v : Int} (hl : r.lo ≤ v) (hs : v < r.lo + r.perm.size) :
    ∃ i, ∃ h : i < r.perm.size, v = r.lo + i ∧ r.map v = r.lo + r.perm[i] := by
  have hi : (v - r.lo).toNat < r.perm.size := by omega
  refine ⟨_, hi, by omega, ?_⟩
  simp only [map, ite_eq_left hl, Array.getElem?_eq_getElem hi]

private theorem map_of_not {v : Int} (h : ¬ (r.lo ≤ v ∧ v < r.lo + r.perm.size)) :
    r.map v = v := by
  unfold map
  split
  · rw [Array.getElem?_eq_none (by omega)]
  · rfl

private theorem map_inj (hn : r.perm.toList.Nodup) (hb : ∀ c ∈ r.perm.toList, c < r.perm.size)
    {v w : Int} (h : r.map v = r.map w) : v = w := by
  have range : ∀ i (hi : i < r.perm.size),
      r.lo ≤ r.lo + r.perm[i] ∧ r.lo + r.perm[i] < r.lo + r.perm.size :=
    fun i hi => ⟨by omega, by have := hb _ (Array.getElem_mem_toList hi); omega⟩
  by_cases hv : r.lo ≤ v ∧ v < r.lo + r.perm.size <;>
    by_cases hw : r.lo ≤ w ∧ w < r.lo + r.perm.size
  · obtain ⟨i, hi, rfl, hvi⟩ := map_of_lt hv.1 hv.2
    obtain ⟨j, hj, rfl, hwj⟩ := map_of_lt hw.1 hw.2
    rw [hvi, hwj] at h
    have : r.perm.toList[i] = r.perm.toList[j] := by simp only [Array.getElem_toList]; omega
    rw [hn.getElem_inj.mp this]
  · rw [map_of_not hw] at h
    obtain ⟨i, hi, -, hvi⟩ := map_of_lt hv.1 hv.2
    have := range i hi
    omega
  · rw [map_of_not hv] at h
    obtain ⟨j, hj, -, hwj⟩ := map_of_lt hw.1 hw.2
    have := range j hj
    omega
  · rwa [map_of_not hv, map_of_not hw] at h

private theorem eval_state {e : Expr} (h : r.free e = true) (s t : State) :
    e.eval (r.state s) (r.state t) = e.eval s t := by
  unfold free at h
  rw [(Agrees.expr (and_absorbs (· != r.x)) (Agrees.start true) e).1, Expr.leafNames_names,
    foldl_and_all, Bool.true_and, List.all_eq_true] at h
  exact e.eval_congr fun n m => by simp [state, show n ≠ r.x by simpa using h n m]

private theorem eval_atom (hinj : ∀ v w, r.map v = r.map w → v = w) {e e' : Expr}
    (h : r.atom e = some e') (s t : State) : e'.eval (r.state s) (r.state t) = e.eval s t := by
  have hdec v w : decide (r.map v = r.map w) = decide (v = w) :=
    decide_eq_decide.mpr ⟨hinj v w, congrArg r.map⟩
  unfold atom at h
  split at h
  · cases h; split <;> next hy => simp [Expr.eval, BinOp.eval, state, hdec, hy] <;> rfl
  · cases h; split <;> next hy => simp [Expr.eval, BinOp.eval, state, hdec, hy] <;> rfl
  all_goals split at h <;> cases h
  all_goals first
    | exact eval_state ‹_› s t
    | next y z _ => by_cases y = r.x <;> by_cases z = r.x <;>
        simp_all [Expr.eval, BinOp.eval, state] <;> rfl

private theorem eval_expr (hinj : ∀ v w, r.map v = r.map w → v = w) :
    ∀ {e e' : Expr}, r.expr e = some e' → ∀ s t, e'.eval (r.state s) (r.state t) = e.eval s t
  | .ite c a b, e', h, s, t => by
      simp only [expr, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
      obtain ⟨c', hc, a', ha, b', hb, rfl⟩ := h
      simp only [Expr.eval, eval_atom hinj hc, eval_expr hinj ha, eval_expr hinj hb]
  | .const _, _, h, s, t | .var _, _, h, s, t | .next _, _, h, s, t | .un _ _, _, h, s, t
  | .bin _ _ _, _, h, s, t => eval_atom hinj h s t

end Recoding

namespace Program

variable {P : Program}

private theorem correct_of_recoding {r : Recoding} (hv : r.valid P = true)
    (h : (r.program P).Correct) : P.Correct := by
  simp only [Recoding.valid, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.isEmpty_iff,
    List.mem_append, List.mem_range] at hv
  obtain ⟨⟨⟨⟨hs, hm⟩, ha⟩, hf⟩, hl⟩ := hv
  have hp : r.perm.toList.Perm (List.range r.perm.size) :=
    (List.mergeSort_perm _ _).symm.trans (by rw [hs])
  have hb : ∀ c ∈ r.perm.toList, c < r.perm.size := fun c m => List.mem_range.mp (hp.subset m)
  have hinj v w := Recoding.map_inj (hp.nodup_iff.mpr List.nodup_range) hb (v := v) (w := w)
  have keep {f : Expr → Option Expr}
      (hf : ∀ {e e'}, f e = some e' → ∀ s t, e'.eval (r.state s) (r.state t) = e.eval s t)
      {l : List Expr} {s t : State} (hl : ∀ e ∈ l, e.holds s t = true) :
      ∀ e ∈ l.filterMap f, e.holds (r.state s) (r.state t) = true := fun e' m => by
    obtain ⟨e, he, h'⟩ := List.mem_filterMap.mp m
    simp only [Expr.holds, hf h']
    exact hl e he
  have none : ∀ a, a ∉ (r.program P).assigns := by simp [Recoding.program, ha]
  have init s (hs : P.InitialAt s) : (r.program P).InitialAt (r.state s) :=
    ⟨keep (Recoding.eval_atom hinj) hs.1, fun a m => absurd m (none a)⟩
  have invar s (hs : P.InvarAt s) : (r.program P).InvarAt (r.state s) :=
    ⟨fun y => by
      simp only [Recoding.state]
      split
      · next hy =>
        subst hy
        by_cases hv : r.lo ≤ s r.x ∧ s r.x < r.lo + r.perm.size
        · obtain ⟨i, hi, -, he⟩ := Recoding.map_of_lt hv.1 hv.2
          rw [he]
          exact hm _ (hb _ (Array.getElem_mem_toList hi))
        · rw [Recoding.map_of_not hv]; exact hs.1 _
      · exact hs.1 y,
     keep (Recoding.eval_atom hinj) hs.2.1, fun a m => absurd m (none a)⟩
  have trans s t (hs : P.TransAt s t) : (r.program P).TransAt (r.state s) (r.state t) :=
    ⟨keep (Recoding.eval_expr hinj) hs.1, fun a m => absurd m (none a)⟩
  have spec : ∀ e ∈ P.fairness ++ P.invarSpecs, ∀ s, e.holdsAt (r.state s) = e.holdsAt s :=
    fun e m s => by
      simp only [Expr.holdsAt, Expr.holds, Recoding.eval_state (hf e (List.mem_append.mp m))]
  refine ⟨fun p m π n path => ?_, fun φ m π path fair => ?_⟩
  · rw [← spec p (List.mem_append_right _ m)]
    exact h.1 p m _ n
      ⟨init _ path.1, fun i hi => invar _ (path.2.1 i hi), fun i hi => trans _ _ (path.2.2 i hi)⟩
  · have hφ := hl φ m
    rw [(Agrees.ltl (and_absorbs (· != r.x)) φ (Agrees.start true)).1, foldl_and_all,
      Bool.true_and, List.all_eq_true] at hφ
    refine (Ltl.holds_congr φ (fun k n hn => ?_) 0).mp
      (h.2 φ m _ ⟨init _ path.1, fun i => invar _ (path.2.1 i), fun i => trans _ _ (path.2.2 i)⟩
        fun e he k => ?_)
    · simp [Recoding.state, show n ≠ r.x by simpa using hφ n hn]
    · obtain ⟨j, hj, hh⟩ := fair e he k
      exact ⟨j, hj, by rw [spec e (List.mem_append_left _ he)]; exact hh⟩

end Program

/-- The value of name `y` before the renumbering `r`, if any, from its value `v` after it: for
reading traces. -/
def Recoding.before : Option Recoding → Name → Int → Int
  | some r, y, v =>
      if y = r.x ∧ r.lo ≤ v then
        match r.perm.idxOf? (v - r.lo).toNat with
        | some i => r.lo + i
        | none => v
      else v
  | none, _, v => v

/-- The rows `c ? next y = v` with `c` a comparison `z = k` and `v` a constant, along the `else`s
of `d`: `(k, v)`. -/
def Expr.rows : Expr → List (Int × Int)
  | .ite (.bin .eq (.var _) (.const k)) (.bin .eq (.next _) (.const v)) e => (k, v) :: e.rows
  | .ite _ _ e => e.rows
  | _ => []

/-- The `rows` of the first group `x = lo + i` along the `else`s of `d`, at `i` of `a`. -/
def Expr.groupRows (x : Name) (lo : Int) :
    Expr → Array (Option (List (Int × Int))) → Array (Option (List (Int × Int)))
  | .ite (.bin .eq (.var y) (.const k)) t e, a =>
      let i := (k - lo).toNat
      e.groupRows x lo (if y = x ∧ lo ≤ k ∧ a[i]? = some none then a.set! i t.rows else a)
  | .ite _ _ e, a => e.groupRows x lo a
  | _, a => a

/-- A renumbering of the name `x` whose definition is a table grouped by `x` (`groupTable`), the
`state` of a RERS program: its values sorted by the rows of their groups in the other tables, the
inputs with a value (the transitions that `prune` keeps) first and their values second, so that
values with alike rows get adjacent codes and share multiplexers. -/
def Program.recoding? (P : Program) : Option Recoding := do
  let x ← (P.trans.find? fun d => match d, d.defTarget? with
    | .ite c _ _, some x => (c.key x).isSome
    | _, _ => false).bind Expr.defTarget?
  let (lo, hi) := (P.typeOf x).bounds
  let n := (hi - lo + 1).toNat
  let groups := (P.trans.filter (·.defTarget? != some x)).map fun d =>
    d.groupRows x lo (.replicate n none)
  let sig (i : Nat) : List Int × List Int × Nat :=
    let rows := groups.flatMap fun g => (g[i]?.join).getD []
    (rows.map (·.1), rows.map (·.2), i)
  let order := ((List.range n).map sig).mergeSort fun a b =>
    decide (a.1 < b.1) ||
      a.1 == b.1 && (decide (a.2.1 < b.2.1) || a.2.1 == b.2.1 && decide (a.2.2 ≤ b.2.2))
  return ⟨x, lo, order.zipIdx.foldl (fun p (s, k) => p.set! s.2.2 k)
    (Array.replicate order.length 0)⟩

/-! ## The reduced program -/

/-- The program whose constraints `toAiger P` translates, and the renumbering of its values: that
of `recoding?` when it is valid and renumbers every constraint, which keeps the paths up to the
renumbering (`Program.correct_of_recoding`). -/
def Program.reduction (P : Program) : Program × Option Recoding :=
  let Q := P.lower.assume.prune
  match Q.recoding? with
  | some r =>
      let R := r.program Q
      let count (P : Program) := (P.init ++ P.invar ++ P.trans).length
      if r.valid Q && count R == count Q then (R, some r) else (Q, none)
  | none => (Q, none)

/-- The program whose constraints `toAiger P` translates. -/
def Program.reduced (P : Program) : Program := P.reduction.1

namespace Program

variable {P : Program}

theorem correct_of_reduced (h : P.reduced.Correct) : P.Correct := by
  unfold reduced reduction at h
  dsimp only at h
  refine correct_of_lower (correct_of_assume (correct_of_prune ?_))
  split at h
  · split at h
    · exact correct_of_recoding (Bool.and_eq_true .. |>.mp ‹_›).1 h
    · exact h
  · exact h

/-- The reductions keep the invariant specifications and the number of LTL specifications. -/
theorem specs_reduced :
    P.reduced.invarSpecs = P.invarSpecs ∧ P.reduced.ltlSpecs.length = P.ltlSpecs.length := by
  have h : P.lower.assume.prune.invarSpecs = P.invarSpecs ∧
      P.lower.assume.prune.ltlSpecs.length = P.ltlSpecs.length := by
    unfold prune assume
    dsimp only
    split <;> split <;> first | exact ⟨rfl, List.length_map ..⟩ | exact ⟨rfl, rfl⟩
  unfold reduced reduction
  dsimp only
  split
  · split <;> exact h
  · exact h

end Program

end Smv
end MCHammer