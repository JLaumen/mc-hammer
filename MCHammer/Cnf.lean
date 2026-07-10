module

public import MCHammer.Aig
public import Std.Sat.CNF.Relabel

@[expose] public section

/-!
# CNF encoding of AIG roots

`encode` turns a root literal of an `Aig` into a CNF that says the root is false. The SAT view
of the gates (`view`) is computed once for all roots: a gate `¬(c ∧ t) ∧ ¬(¬c ∧ e)` is an ITE (an
XOR when `e = ¬t`), and an AND gate absorbs the positive operands that are AND gates used nowhere
else, which yields conjunctions of any width (runs). Per root, only the gates in its cone are
encoded, each only in the polarities in which it is used (Plaisted–Greenbaum), and the root
gate's literal is replaced by its required constant. CNF variable `v` is AIG variable `v` until
`compact` numbers the variables densely.

Soundness does not depend on any of these choices: every clause holds in every valuation that is
sound for the `Aig` and makes the root false, so an unsatisfiable CNF proves the root in every
sound valuation (`eval_of_encode_unsat`).
-/

namespace MCHammer.Cnf

open Aiger Aig Std.Sat

/-- A gate's definition in the SAT view. -/
inductive Def where
  | and (args : Array Nat)
  | ite (c t e : Nat)
  deriving Inhabited

/-- The value of a definition. -/
def Def.eval (σ : Nat → Bool) : Def → Bool
  | .and args => args.all (Lit.eval σ)
  | .ite c t e => if Lit.eval σ c then Lit.eval σ t else Lit.eval σ e

/-- The operands of the gate defining variable `v`. -/
@[inline] def operands (aig : Aig) (v : Nat) : Option (Nat × Nat) :=
  if aig.base < v then aig.gates[v - (aig.base + 1)]? else none

private theorem operands_eval {σ : Nat → Bool} {aig : Aig} (sound : aig.Sound σ) {v a b : Nat}
    (h : operands aig v = some (a, b)) : Lit.eval σ (2 * v) = (Lit.eval σ a && Lit.eval σ b) := by
  unfold operands at h
  split at h
  · obtain ⟨hk, he⟩ := Array.getElem?_eq_some_iff.mp h
    have := sound _ hk
    rw [show aig.base + 1 + (v - (aig.base + 1)) = v by omega, he] at this
    rw [Lit.eval_two_mul (by omega), this]
  · cases h

/-- The operands of the gate that the inverted literal `l` negates. -/
@[inline] def negated (aig : Aig) (l : Nat) : Option (Nat × Nat) :=
  if l % 2 = 1 then operands aig (l / 2) else none

private theorem negated_eval {σ : Nat → Bool} {aig : Aig} (sound : aig.Sound σ) {l a b : Nat}
    (h : negated aig l = some (a, b)) : Lit.eval σ l = !(Lit.eval σ a && Lit.eval σ b) := by
  unfold negated at h
  split at h
  · rw [show l = neg (2 * (l / 2)) by unfold neg; omega, eval_neg, operands_eval sound h]
  · cases h

/-- Gate `k` as an ITE if it is one, or else as a binary conjunction. -/
def recognize (aig : Aig) (k : Nat) : Def :=
  match aig.gates[k]? with
  | none => .and #[]
  | some (a, b) =>
      match negated aig a, negated aig b with
      | some (a1, a2), some (b1, b2) =>
          if b1 = neg a1 then .ite a1 (neg a2) (neg b2)
          else if b2 = neg a1 then .ite a1 (neg a2) (neg b1)
          else if b1 = neg a2 then .ite a2 (neg a1) (neg b2)
          else if b2 = neg a2 then .ite a2 (neg a1) (neg b1)
          else .and #[a, b]
      | _, _ => .and #[a, b]

private theorem recognize_eval {σ : Nat → Bool} {aig : Aig} (sound : aig.Sound σ) {k : Nat}
    (hk : k < aig.gates.size) : σ (aig.base + 1 + k) = (recognize aig k).eval σ := by
  have hg := sound k hk
  unfold recognize
  rw [Array.getElem?_eq_getElem hk]
  generalize aig.gates[k] = g at hg
  obtain ⟨a, b⟩ := g
  simp only at hg ⊢
  rw [hg]
  split
  · next a1 a2 b1 b2 ha hb =>
    rw [negated_eval sound ha, negated_eval sound hb]
    repeat' split
    all_goals
      try subst_vars
      cases h1 : Lit.eval σ a1 <;> cases h2 : Lit.eval σ a2 <;>
        simp [Def.eval, eval_neg, negated_eval sound ha, negated_eval sound hb, h1, h2]
  · simp [Def.eval]

/-- A conjunction of two literals: a gate not recognized as an ITE. -/
def Def.binary : Def → Bool
  | .and args => args.size == 2
  | .ite .. => false

/-- The literals that a definition reads. -/
def Def.inputs : Def → Array Nat
  | .and args => args
  | .ite c t e => #[c, t, e]

/-- How often each variable is read by the recognized gates and the roots,
saturated at 2, plus 4 if a conjunction of two literals reads it positively. -/
def useCounts (aig : Aig) (defs : Array Def) (roots : Array Nat) : Array UInt8 := Id.run do
  let mut uses := Array.replicate (aig.base + 1 + aig.gates.size) (0 : UInt8)
  for d in defs do
    let bit : UInt8 := if d.binary then 4 else 0
    for l in d.inputs do
      uses := uses.modify (l / 2) fun n =>
        (if n &&& 3 < 2 then n + 1 else n) ||| (if l % 2 = 0 then bit else 0)
  for l in roots do
    uses := uses.setIfInBounds (l / 2) 2
  return uses

/-- Variable `v` is a conjunction of two literals that one other such
conjunction alone reads, positively: that one's run absorbs it. -/
@[inline] def absorbed (aig : Aig) (defs : Array Def) (uses : Array UInt8) (v : Nat) : Bool :=
  uses[v]?.getD 0 == 5 && (defs[v - (aig.base + 1)]?.map Def.binary).getD false

/-- Expand the leaves on `stack` into `out`: an absorbed positive literal
contributes the leaves of its operands. Fuel bounds the loop; it plays no
part in the argument. -/
def leaves (aig : Aig) (defs : Array Def) (uses : Array UInt8) :
    Nat → List Nat → Array Nat → Array Nat
  | 0, stack, out => out ++ stack.toArray
  | _ + 1, [], out => out
  | fuel + 1, l :: stack, out =>
      let expand := if l % 2 = 0 ∧ absorbed aig defs uses (l / 2) then operands aig (l / 2)
        else none
      match expand with
      | some (a, b) => leaves aig defs uses fuel (a :: b :: stack) out
      | none => leaves aig defs uses fuel stack (out.push l)

private theorem leaves_eval {σ : Nat → Bool} {aig : Aig} (sound : aig.Sound σ) (defs : Array Def)
    (uses : Array UInt8) (fuel : Nat) (stack : List Nat) (out : Array Nat) :
    (leaves aig defs uses fuel stack out).all (Lit.eval σ) =
      (out.all (Lit.eval σ) && stack.all (Lit.eval σ)) := by
  induction fuel generalizing stack out with
  | zero => simp [leaves]
  | succ fuel ih =>
      cases stack with
      | nil => simp [leaves]
      | cons l stack =>
          simp only [leaves]
          split
          · next a b he =>
            have hl : Lit.eval σ l = (Lit.eval σ a && Lit.eval σ b) := by
              split at he
              · next hc => rw [show l = 2 * (l / 2) by have := hc.1; omega, operands_eval sound he]
              · cases he
            rw [ih]; simp [hl, Bool.and_assoc]
          · rw [ih]; simp [Bool.and_assoc]

/-- The SAT view of all gates, for a set of roots. -/
structure View (aig : Aig) where
  defs : Array Def
  correct : ∀ σ, aig.Sound σ → ∀ k (h : k < defs.size), σ (aig.base + 1 + k) = defs[k].eval σ

/-- Recognize ITEs, then flatten the conjunctions that are not absorbed. -/
def view (aig : Aig) (roots : Array Nat) : View aig :=
  let recognized := (Array.range aig.gates.size).map (recognize aig)
  let uses := useCounts aig recognized roots
  let fuel := 2 * aig.gates.size + 2
  let flatten (k : Nat) (d : Def) : Def :=
    match aig.gates[k]? with
    | some g =>
        if d.binary && !absorbed aig recognized uses (aig.base + 1 + k) then
          .and (leaves aig recognized uses fuel [g.1, g.2] #[])
        else d
    | none => d
  { defs := recognized.mapIdx flatten
    correct := by
      intro σ sound k hk
      simp only [Array.size_mapIdx, Array.size_map, Array.size_range, recognized] at hk
      have hr := recognize_eval sound hk
      simp only [Array.getElem_mapIdx, recognized, Array.getElem_map, Array.getElem_range, flatten,
        Array.getElem?_eq_getElem hk]
      split
      · simp only [Def.eval]; rw [leaves_eval sound]; simp [sound k hk]
      · exact hr }

/-! ## Encoding one root -/

/-- `Std.Sat` literal of an AIGER literal: its variable and whether it is positive. -/
@[inline] def literal (l : Nat) : Nat × Bool := (l / 2, l % 2 == 0)

/-- The clauses of `o → d`, without their first literal `¬o`. -/
def Def.posTails : Def → List (List Nat)
  | .and args => args.toList.map fun x => [x]
  | .ite c t e => [[neg c, t], [c, e]]

/-- The clauses of `d → o`, without their first literal `o`. -/
def Def.negTails : Def → List (List Nat)
  | .and args => [args.toList.map neg]
  | .ite c t e => [[neg c, neg t], [c, neg e]]

private theorem posTails_hold {σ : Nat → Bool} {d : Def} (h : d.eval σ = true) :
    ∀ c ∈ d.posTails, c.any (Lit.eval σ) = true := by
  cases d with
  | and args =>
      simp only [Def.posTails, List.mem_map, Array.mem_toList_iff]
      rintro _ ⟨x, hx, rfl⟩
      simpa using Array.all_eq_true_iff_forall_mem.mp h x hx
  | ite c t e =>
      simp only [Def.eval] at h
      simp only [Def.posTails, List.mem_cons, List.mem_nil_iff, or_false]
      rintro _ (rfl | rfl) <;> cases hc : Lit.eval σ c <;> simp_all [eval_neg]

private theorem negTails_hold {σ : Nat → Bool} {d : Def} (h : d.eval σ = false) :
    ∀ c ∈ d.negTails, c.any (Lit.eval σ) = true := by
  cases d with
  | and args =>
      simp only [Def.negTails, List.mem_cons, List.mem_nil_iff, or_false]
      rintro _ rfl
      simp only [Def.eval, Array.all_eq_false'] at h
      obtain ⟨x, hx, hv⟩ := h
      simp only [List.any_map, List.any_eq_true, Array.mem_toList_iff, Function.comp_apply]
      exact ⟨x, hx, by simp [eval_neg, hv]⟩
  | ite c t e =>
      simp only [Def.eval] at h
      simp only [Def.negTails, List.mem_cons, List.mem_nil_iff, or_false]
      rintro _ (rfl | rfl) <;> cases hc : Lit.eval σ c <;> simp_all [eval_neg]

/-- The valuation of CNF variables that a valuation of AIG variables gives. -/
private def cnfValuation (σ : Nat → Bool) (v : Nat) : Bool := if v = 0 then false else σ v

private theorem eval_literal (σ : Nat → Bool) (l : Nat) :
    (cnfValuation σ (literal l).1 == (literal l).2) = Lit.eval σ l := by
  simp only [literal, cnfValuation, Lit.eval, Lit.var, Lit.inverted]
  rcases Nat.mod_two_eq_zero_or_one l with h | h <;> simp [h] <;> rfl

private theorem eval_ofLiterals (a : Nat → Bool) (l : List (Literal Nat)) :
    (CNF.Clause.ofLiterals l).eval a = l.any fun (i, n) => a i == n := by
  rw [Bool.eq_iff_iff, ← CNF.Clause.sat_def, CNF.Clause.sat_iff_exists_mem_eq]
  simp [← CNF.Clause.mem_literals_iff]

/-- Append the clause `c`. -/
@[inline] def push (cnf : Array (CNF.Clause Nat)) (c : List Nat) : Array (CNF.Clause Nat) :=
  cnf.push (.ofLiterals (c.map literal))

/-- Demand polarities `p` and `n` of literal `l`: of the gate it reads, bit 1
for `p` (encode `v → d`), bit 2 for `n` (encode `d → v`). -/
@[inline] def demand (aig : Aig) (bits : Array UInt8) (l : Nat) (p n : Bool) : Array UInt8 :=
  let (p, n) := if l % 2 = 1 then (n, p) else (p, n)
  let mask : UInt8 := (if p then 1 else 0) ||| (if n then 2 else 0)
  if aig.base < l / 2 then bits.modify (l / 2 - (aig.base + 1)) (· ||| mask) else bits

/-- The demands of a definition in polarities `p` and `n` on its inputs. -/
def Def.demands (aig : Aig) (bits : Array UInt8) (p n : Bool) : Def → Array UInt8
  | .and args => args.foldl (fun bits x => demand aig bits x p n) bits
  | .ite c t e => demand aig (demand aig (demand aig bits c true true) t p n) e p n

/-- Gates `k - 1` down to `0`: emit the clauses of each demanded gate in its
polarities, and pass its demands on. -/
def emit (aig : Aig) (view : View aig) :
    Nat → Array UInt8 × Array (CNF.Clause Nat) → Array UInt8 × Array (CNF.Clause Nat)
  | 0, acc => acc
  | k + 1, (bits, cnf) =>
      let b := bits[k]?.getD 0
      match view.defs[k]? with
      | some d =>
          if b == 0 then emit aig view k (bits, cnf) else
          let p := b &&& 1 != 0
          let n := b &&& 2 != 0
          let o := 2 * (aig.base + 1 + k)
          let cnf := if p then d.posTails.foldl (fun cnf c => push cnf (neg o :: c)) cnf else cnf
          let cnf := if n then d.negTails.foldl (fun cnf c => push cnf (o :: c)) cnf else cnf
          emit aig view k (d.demands aig bits p n, cnf)
      | none => emit aig view k (bits, cnf)

/-- The CNF that says `root` is false. The root gate's variable is replaced by
its required value: its clauses lose their first literal. -/
def encode {aig : Aig} (view : View aig) (root : Nat) : CNF Nat :=
  if root = 1 then ⟨#[.empty]⟩ else
  let v := root / 2
  if h : aig.base < v ∧ v - (aig.base + 1) < view.defs.size then
    let k := v - (aig.base + 1)
    let d := view.defs[k]
    -- With the root false, `v` is true exactly when the root is inverted.
    let p := root % 2 == 1
    let bits := d.demands aig (Array.replicate view.defs.size 0) p !p
    let cnf := (if p then d.posTails else d.negTails).foldl push #[]
    ⟨(emit aig view k (bits, cnf)).2⟩
  else ⟨push #[] [neg root]⟩

private theorem push_hold {σ : Nat → Bool} {cnf : Array (CNF.Clause Nat)} {c : List Nat}
    (hcnf : ∀ x ∈ cnf, x.eval (cnfValuation σ) = true) (hc : c.any (Lit.eval σ) = true) :
    ∀ x ∈ push cnf c, x.eval (cnfValuation σ) = true := by
  intro x hx
  rcases Array.mem_push.mp hx with hx | rfl
  · exact hcnf x hx
  · simpa [eval_ofLiterals, List.any_map, Function.comp_def, eval_literal] using hc

/-- The clauses `f c` for `c ∈ cs`, appended if `b`, hold if they hold when `b`. -/
private theorem foldl_push_hold {σ : Nat → Bool} (b : Bool) {cnf : Array (CNF.Clause Nat)}
    {cs : List (List Nat)} (f : List Nat → List Nat)
    (hcnf : ∀ x ∈ cnf, x.eval (cnfValuation σ) = true)
    (hcs : b → ∀ c ∈ cs, (f c).any (Lit.eval σ) = true) :
    ∀ x ∈ (if b then cs.foldl (fun cnf c => push cnf (f c)) cnf else cnf),
      x.eval (cnfValuation σ) = true := by
  cases b
  · exact hcnf
  · induction cs generalizing cnf with
    | nil => exact hcnf
    | cons c cs ih =>
        exact ih (push_hold hcnf (hcs rfl c (by simp))) fun _ c h => hcs rfl c (by simp [h])

private theorem emit_hold {σ : Nat → Bool} {aig : Aig} (sound : aig.Sound σ) (view : View aig)
    (k : Nat) (acc : Array UInt8 × Array (CNF.Clause Nat))
    (hacc : ∀ x ∈ acc.2, x.eval (cnfValuation σ) = true) :
    ∀ x ∈ (emit aig view k acc).2, x.eval (cnfValuation σ) = true := by
  induction k generalizing acc with
  | zero => exact hacc
  | succ k ih =>
      obtain ⟨bits, cnf⟩ := acc
      simp only [emit]
      split
      · next d hd =>
        obtain ⟨hk, rfl⟩ := Array.getElem?_eq_some_iff.mp hd
        have hv : Lit.eval σ (2 * (aig.base + 1 + k)) = view.defs[k].eval σ := by
          rw [Lit.eval_two_mul (by omega), view.correct σ sound k hk]
        split
        · exact ih _ hacc
        · refine ih _ (foldl_push_hold _ _ (foldl_push_hold _ _ hacc fun _ c hc => ?_)
            fun _ c hc => ?_) <;> cases hd : view.defs[k].eval σ
          · simp [eval_neg, hv, hd]
          · simp [posTails_hold hd c hc]
          · simp [negTails_hold hd c hc]
          · simp [hv, hd]
      · exact ih _ hacc

/-- Refuting the CNF proves the root in every sound valuation. -/
theorem eval_of_encode_unsat {aig : Aig} {view : View aig} {root : Nat}
    (h : (encode view root).Unsat) {σ : Nat → Bool} (sound : aig.Sound σ) :
    Lit.eval σ root = true := by
  cases hroot : Lit.eval σ root
  case true => rfl
  apply absurd (h (cnfValuation σ))
  simp only [Bool.not_eq_false]
  unfold encode
  split
  · subst_vars; simp at hroot
  simp only
  split
  · next hv =>
    simp only [CNF.eval, Array.all_eq_true_iff_forall_mem]
    apply emit_hold sound
    have hd := view.correct σ sound _ hv.2
    rw [show aig.base + 1 + (root / 2 - (aig.base + 1)) = root / 2 by omega] at hd
    have hr : σ (root / 2) = (root % 2 == 1) := by
      simpa [Lit.eval, Lit.var, Lit.inverted, show root / 2 ≠ 0 by omega] using hroot
    split
    · next hp =>
      exact foldl_push_hold true id (by simp) fun _ c hc =>
        posTails_hold (by rw [← hd, hr, hp]) c hc
    · next hp =>
      exact foldl_push_hold true id (by simp) fun _ c hc =>
        negTails_hold (by rw [← hd, hr]; simpa using hp) c hc
  · simp [CNF.eval, push, eval_ofLiterals, eval_literal, eval_neg, hroot]

/-! ## Dense numbering -/

/-- Number the variables below `size` densely, in order of first occurrence.
The inverse is checked, so the numbering needs no proof. -/
def compact (cnf : CNF Nat) (size : Nat) :
    { dense : CNF Nat // dense.Unsat → cnf.Unsat } := Id.run do
  let mut map := Array.replicate size 0
  let mut inverse := #[]
  for c in cnf.clauses do
    for v in c.atoms do
      if map[v]?.getD 1 == 0 then
        inverse := inverse.push v
        map := map.set! v inverse.size
  let rename v := map[v]?.getD 0 - 1
  if h : cnf.clauses.all (·.atoms.all fun v => inverse[rename v]? == some v) then
    return ⟨cnf.relabel rename, (CNF.unsat_relabel_iff fun {v w} hv hw he => by
      have inv : ∀ {u}, cnf.VarMem u → inverse[rename u]? = some u := by
        intro u ⟨c, hc, hm⟩
        obtain ⟨p, hp⟩ := CNF.Clause.VarMem_iff_exists_mem_literals.mp hm
        have hm : u ∈ c.atoms := by
          rw [← Array.mem_toList_iff, ← CNF.Clause.Internal.map_fst_literals]
          exact List.mem_map.mpr ⟨(u, p), hp, rfl⟩
        simpa using Array.all_eq_true_iff_forall_mem.mp
          (Array.all_eq_true_iff_forall_mem.mp h c hc) u hm
      have := inv hv
      rw [he, inv hw] at this
      exact (Option.some.inj this).symm).mp⟩
  else return ⟨cnf, id⟩

end MCHammer.Cnf
