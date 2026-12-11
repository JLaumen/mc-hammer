module

@[expose] public section

/-!
# Packing Lean values into bit-vectors

A `Packable α` is a bit-level representation of `α`: a width, a `pack` into a bit-vector of that
width and an `unpack` back that undoes it on the values it calls valid: every value, except that a
number must lie in the interval its packing was given (`Packable.int`, `Packable.nat`).
`mc_hammer` builds one for the state and the input type of a machine from the combinators below
and passes it explicitly to `Machine.alwaysUnder_of_obeys`, so `Packable` is a structure, not a
class. The bodies of `pack` and `unpack` are plain lambdas over `++`, `extractLsb'`,
`BitVec.ofBool` and `getLsbD 0`, so that their unfoldings, which `mc_hammer` builds directly, are
the operations the reflected `Term` evaluates to.
-/

namespace MCHammer.Machine

variable {α β : Type}

/-- A bit-level representation of `α`: `unpack` is a left inverse of `pack` on the values that
`valid` accepts, all of them unless `α` has a number in an interval (`Packable.int`, `.nat`). -/
structure Packable (α : Type) where
  width : Nat
  pack : α → BitVec width
  unpack : BitVec width → α
  valid : α → Bool
  unpack_pack : ∀ a, valid a = true → unpack (pack a) = a

/-- A bit-vector is its own packing. -/
def Packable.bitVec (n : Nat) : Packable (BitVec n) where
  width := n
  pack v := v
  unpack v := v
  valid _ := true
  unpack_pack _ _ := rfl

/-- A `Bool` is one bit. -/
def Packable.bool : Packable Bool where
  width := 1
  pack b := BitVec.ofBool b
  unpack v := v.getLsbD 0
  valid _ := true
  unpack_pack b _ := by cases b <;> rfl

/-- `Unit` needs no bits. -/
def Packable.unit : Packable Unit where
  width := 0
  pack _ := 0#0
  unpack _ := ()
  valid _ := true
  unpack_pack _ _ := rfl

/-- An integer of the interval `lo … hi`, in `w` bits of two's complement that hold it. -/
def Packable.int (w : Nat) (lo hi : Int)
    (h : -((2 ^ w : Nat) : Int) ≤ 2 * lo ∧ 2 * hi < ((2 ^ w : Nat) : Int)) : Packable Int where
  width := w
  pack x := BitVec.ofInt w x
  unpack v := v.toInt
  valid x := decide (lo ≤ x ∧ x ≤ hi)
  unpack_pack x hx := by
    simp only [decide_eq_true_eq] at hx
    rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le_mul_two] <;> omega

/-- A natural number of the interval `lo … hi`, in `w` bits that hold it. It is packed through
`Int`: `bv_normalize` loops on three or more appended `BitVec.ofNat` of non-literals. -/
def Packable.nat (w lo hi : Nat) (h : hi < 2 ^ w) : Packable Nat where
  width := w
  pack x := BitVec.ofInt w x
  unpack v := v.toNat
  valid x := decide (lo ≤ x ∧ x ≤ hi)
  unpack_pack x hx := by
    simp only [decide_eq_true_eq] at hx
    rw [BitVec.ofInt_natCast, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- A pair, first component in the low bits: `pack (a, b) = B.pack b ++ A.pack a`. The width is
`B.width + A.width`, the width of that append. -/
def Packable.prod (A : Packable α) (B : Packable β) : Packable (α × β) where
  width := B.width + A.width
  pack p := B.pack p.2 ++ A.pack p.1
  unpack v := (A.unpack (v.extractLsb' 0 A.width), B.unpack (v.extractLsb' A.width B.width))
  valid p := A.valid p.1 && B.valid p.2
  unpack_pack p h := by
    rw [Bool.and_eq_true] at h
    simp only [BitVec.extractLsb'_append_eq_right, BitVec.extractLsb'_append_eq_left,
      A.unpack_pack _ h.1, B.unpack_pack _ h.2]

/-- Pack `α` through a retraction onto a packable `β`. -/
def Packable.ofRetract (B : Packable β) (to : α → β) (from_ : β → α)
    (h : ∀ a, from_ (to a) = a) : Packable α where
  width := B.width
  pack a := B.pack (to a)
  unpack v := from_ (B.unpack v)
  valid a := B.valid (to a)
  unpack_pack a hv := by rw [B.unpack_pack _ hv, h]

end MCHammer.Machine
