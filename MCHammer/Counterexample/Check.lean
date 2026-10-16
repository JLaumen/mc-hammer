module

public import MCHammer.Aig

@[expose] public section

/-!
# Checking counterexample traces

A trace of `len` states is given by its columns: bit `t` of the column of variable `v` is the value
of `v` in state `t`. The columns are stored in a binary trie (`Columns`) indexed by variable number.

`checkColumns c len columns` accepts the trace when

* the first state satisfies the reset equations,
* every state satisfies the AND equations and the state constraints, and
* adjacent states follow the latch next-state functions.

Each AND gate, constraint, and latch is checked for all states at once by a few `Nat` bit operations
on its columns (`checkColumns_spec`). `checkUnsafe` adds that a safety property holds in the last
state, and `checkUnsafe_spec` makes acceptance a proof of `c.IsUnsafe`. `checkLasso` adds that the
last state steps back to state `loop` and that every fairness literal and every literal of a justice
property holds in some state from `loop` on, and `checkLasso_spec` makes acceptance a proof of
`c.IsNotLive`.

A compiled check: `mc_hammer` proves `checkUnsafe` or `checkLasso` of the trace by `nativeEqTrue`
(`nativeCheck`).
-/

namespace MCHammer
namespace Aiger
namespace Counterexample

/-- A binary trie of trace columns, indexed by the bits of a variable number from the least
significant bit. Every index reaches some leaf. A leaf packs the columns of all indices that reach
it, `width` bits each, ordered by the index bits that remain below the path; bits of a column at or
above the trace length are ignored by the checks, so a lookup needs no mask. -/
inductive Columns where
  | leaf (block width : Nat)
  | node (even odd : Columns)

namespace Columns

/-- The entry at `index`, with the entries above it in its leaf in the higher bits. -/
def get : Columns → Nat → Nat
  | .leaf block width, index => block >>> (index * width)
  | .node even odd, index =>
      bif index &&& 1 == 0 then even.get (index >>> 1) else odd.get (index >>> 1)

/-- The column of variable `v`. Variable 0 and variables above `maxVar` are constantly false, as in
`Lit.evalAt`. -/
def var (columns : Columns) (maxVar v : Nat) : Nat :=
  if v == 0 || maxVar < v then 0 else columns.get v

/-- The column of a literal; `mask` covers the states of the trace. -/
def lit (columns : Columns) (maxVar mask : Nat) (lit : Lit) : Nat :=
  columns.var maxVar lit.var ^^^ (bif lit.inverted then mask else 0)

end Columns

/-- `x` and `y` agree on the bits set in `mask`. -/
def agree (mask x y : Nat) : Bool :=
  (x ^^^ y) &&& mask == 0

/-- The trace is a run of `c`: reset, AND equations, constraints, and latch transitions hold. -/
def checkColumns (c : Circuit) (len : Nat) (columns : Columns) : Bool :=
  let mask := 2 ^ len - 1
  let lit := columns.lit c.maxVar mask
  0 < len &&
    c.ands.toList.all (fun gate =>
      agree mask (lit gate.lhs) (lit gate.rhs0 &&& lit gate.rhs1)) &&
    c.constraints.toList.all (fun constraint => agree mask (lit constraint) mask) &&
    c.latches.toList.all (fun latch =>
      let current := columns.var c.maxVar latch.current.var
      agree 1 current (lit latch.reset) &&
        agree (mask >>> 1) (current >>> 1) (lit latch.next))

/-- The trace is a run of `c` whose last state asserts safety property `index`. -/
def checkUnsafe (c : Circuit) (len : Nat) (columns : Columns) (index : Nat) : Bool :=
  checkColumns c len columns &&
    match c.safetyProperties.toList[index]? with
    | some property => (columns.lit c.maxVar (2 ^ len - 1) property).testBit (len - 1)
    | none => false

/-- The trace is a run of `c` whose last state steps back to state `loop`, and every fairness
literal and every literal of justice property `group` holds in some state from `loop` on. -/
def checkLasso (c : Circuit) (len : Nat) (columns : Columns) (group loop : Nat) : Bool :=
  let mask := 2 ^ len - 1
  let lit := columns.lit c.maxVar mask
  checkColumns c len columns && loop < len &&
    c.latches.toList.all (fun latch =>
      (columns.var c.maxVar latch.current.var).testBit loop ==
        (lit latch.next).testBit (len - 1)) &&
    match c.justice.toList[group]? with
    | some row =>
        (c.fairness.toList ++ row.toList).all fun signal =>
          (lit signal &&& mask) >>> loop != 0
    | none => false

/-! ## Soundness -/

/-- State `t` of the trace. -/
def state (c : Circuit) (columns : Columns) (t : Nat) : c.Assignment :=
  c.pack fun v => (columns.var c.maxVar v).testBit t

private theorem getLsbD_state (c : Circuit) (columns : Columns) (t v : Nat) :
    (state c columns t).getLsbD v = (columns.var c.maxVar v).testBit t := by
  by_cases bound : v ≤ c.maxVar
  · exact Circuit.getLsbD_pack bound
  · rw [BitVec.getLsbD_of_ge _ _ (by omega)]
    simp [Columns.var, show c.maxVar < v by omega]

private theorem evalAt_state {c : Circuit} {columns : Columns} {len t : Nat} (bound : t < len)
    (lit : Lit) :
    Lit.evalAt (state c columns t) lit = (columns.lit c.maxVar (2 ^ len - 1) lit).testBit t := by
  have mask : (2 ^ len - 1).testBit t = true := by simp [bound]
  unfold Lit.evalAt Lit.eval Columns.lit
  rw [Nat.testBit_xor, getLsbD_state]
  by_cases zero : lit.var = 0
  · cases lit.inverted <;> simp [zero, Columns.var, mask]
  · cases lit.inverted <;> simp [zero, mask]

private theorem testBit_of_agree {mask x y t : Nat} (accepted : agree mask x y = true)
    (inMask : mask.testBit t = true) : x.testBit t = y.testBit t := by
  have bit := congrArg (·.testBit t) (show (x ^^^ y) &&& mask = 0 by simpa [agree] using accepted)
  simp only [Nat.testBit_and, Nat.testBit_xor, inMask, Nat.zero_testBit, Bool.and_true] at bit
  cases hx : x.testBit t <;> cases hy : y.testBit t <;> simp_all

variable {c : Circuit} {len : Nat} {columns : Columns}

/-- An accepted trace of `len` states is a finite trace of `c`. -/
theorem checkColumns_spec (accepted : checkColumns c len columns = true) :
    0 < len ∧ c.system.FiniteTrace (state c columns) (len - 1) := by
  simp only [checkColumns, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at accepted
  obtain ⟨⟨⟨pos, gates⟩, constraints⟩, latches⟩ := accepted
  have constraint {t : Nat} (bound : t < len) : c.system.constraint (state c columns t) := by
    have mask : (2 ^ len - 1).testBit t = true := by simp [bound]
    refine ⟨fun gate member => ?_, fun constraint member => ?_⟩
    · have agreed := testBit_of_agree (gates gate (by simpa using member)) mask
      rw [evalAt_state bound, evalAt_state bound, evalAt_state bound, agreed, Nat.testBit_and]
    · have agreed := testBit_of_agree (constraints constraint (by simpa using member)) mask
      rw [evalAt_state bound, agreed, mask]
  refine ⟨pos, ⟨(constraint pos).1, fun latch member => ?_⟩, constraint pos,
    fun t bound => ⟨fun latch member => ?_, constraint (by omega)⟩⟩
  · have agreed := testBit_of_agree (latches latch (by simpa using member)).1
      (by decide : (1 : Nat).testBit 0 = true)
    rw [getLsbD_state, evalAt_state pos, agreed]
  · have inMask : ((2 ^ len - 1) >>> 1).testBit t = true := by
      rw [Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]; simp; omega
    have agreed := testBit_of_agree (latches latch (by simpa using member)).2 inMask
    rw [Nat.testBit_shiftRight, Nat.add_comm 1 t] at agreed
    rw [getLsbD_state, evalAt_state (by omega : t < len), agreed]

/-- An accepted unsafe trace makes `c` unsafe. -/
theorem checkUnsafe_spec {index : Nat} (accepted : checkUnsafe c len columns index = true) :
    c.IsUnsafe := by
  unfold checkUnsafe at accepted
  split at accepted
  next property isProperty =>
    simp only [Bool.and_eq_true] at accepted
    obtain ⟨pos, trace⟩ := checkColumns_spec accepted.1
    refine trace.not_isSafe fun safe => ?_
    have deasserted := safe property (by simpa using List.mem_of_getElem? isProperty)
    rw [evalAt_state (by omega : len - 1 < len)] at deasserted
    simp [accepted.2] at deasserted
  next => simp at accepted

/-! ## Lassos refute liveness -/

/-- An accepted lasso makes `c` not live. -/
theorem checkLasso_spec {group loop : Nat} (accepted : checkLasso c len columns group loop = true) :
    c.IsNotLive := by
  unfold checkLasso at accepted
  split at accepted
  next row isRow =>
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at accepted
    obtain ⟨⟨⟨run, loopLt⟩, closing⟩, accepting⟩ := accepted
    obtain ⟨nonempty, run⟩ := checkColumns_spec run
    let idx := lassoIndex len loop
    have idxLt (i : Nat) : idx i < len := lassoIndex_lt nonempty loopLt i
    let trace (i : Nat) := state c columns (idx i)
    have infinite : c.system.InfiniteTrace trace := by
      refine ⟨run.1, run.2.1, fun i => ⟨?_, run.constraint (by have := idxLt (i + 1); omega)⟩⟩
      show c.IsTransitionAt (state c columns (idx i)) (state c columns (idx (i + 1)))
      by_cases more : idx i + 1 < len
      · rw [show idx (i + 1) = idx i + 1 from ite_eq_left more]
        exact run.step (by omega)
      · have last : idx i = len - 1 := by have := idxLt i; omega
        rw [show idx (i + 1) = loop from ite_eq_right more, last]
        intro latch member
        rw [getLsbD_state, evalAt_state (by omega : len - 1 < len)]
        simpa using closing latch (by simpa using member)
    intro live
    refine live.not_infOften infinite (List.mem_of_getElem? isRow) fun lit litMem k => ?_
    have seen := accepting lit litMem
    simp only [bne_iff_ne, ne_eq] at seen
    obtain ⟨q, bit⟩ := Nat.exists_testBit_of_ne_zero seen
    rw [Nat.testBit_shiftRight, Nat.testBit_and, Nat.testBit_two_pow_sub_one, Bool.and_eq_true,
      decide_eq_true_eq] at bit
    obtain ⟨asserted, below⟩ := bit
    obtain ⟨i, ki, hit⟩ := lassoIndex_hits nonempty loopLt k (loop + q) (by omega) below
    refine ⟨i, ki, ?_⟩
    simp only [trace, idx]
    rw [hit, evalAt_state below, asserted]
  next => simp at accepted

end Counterexample
end Aiger
end MCHammer
