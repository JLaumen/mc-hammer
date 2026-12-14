module

public import MCHammer.Machine.Semantics
public import Std.Tactic.BVDecide.Bitblast

@[expose] public section

/-!
# Reflected terms

A machine over bit-representable types (`Machine.Packable`) is reflected into `Term`s over its
packed state and input: `Std.Tactic.BVDecide.BVExpr`'s constructors with the two atoms split into
`state` and `input`, plus what a transition function needs and `BVExpr` lacks, a Bool-conditioned
`ite`, the Bool connectives, `==`, `ult` and `getLsbD`, integers (`toInt` of a word, literals,
`+ - *`, negation, comparisons, and `ofInt` back to a word), and `share`, which marks a node for
`Term.blast` to build once however often it occurs. `Term.eval` is one structural recursion
whose right-hand sides are syntactically the operations `bv_normalize` leaves in a term, so that
the reflection lemma `Term.eval s i t = body` holds by `Eq.refl`: the per-design proof is
definitional, as in `bv_decide`. `Term` is reflection syntax only: `Term.blast` builds its gates
(`Machine/Blast`), and `Netlist.toCircuit` the circuit that rIC3 checks (`Machine/Circuit`).

A `Netlist` is a reflected machine: a constant reset, the next-state word, the bad bit `¬ G` and the
constraint bit `A` (constantly `true` for an unguarded goal), and the bits of the atoms of an LTL
property (none for `G`). It denotes the `Machine` over bit-vectors that `Netlist.toMachine` gives,
and `Netlist.Obeys` is its safety: the bad bit is false in every cycle up to which the constraint
bit has been true.
-/

namespace MCHammer.Machine

open Std.Tactic.BVDecide

/-- `Int`, or `Nat` when `nat`. -/
@[reducible] def Num : Bool → Type
  | false => Int
  | true => Nat

instance : (nat : Bool) → DecidableEq (Num nat)
  | false => inferInstanceAs (DecidableEq Int)
  | true => inferInstanceAs (DecidableEq Nat)

/-- A number as an integer. -/
def Num.toInt : (nat : Bool) → Num nat → Int
  | false, v => v
  | true, v => (v : Int)

/-- The value kinds a transition function manipulates. -/
inductive Kind where
  | bv (w : Nat)
  | bool
  /-- `Int`, or `Nat` when `nat`. -/
  | num (nat : Bool)
  deriving DecidableEq

/-- The Lean type of a kind. -/
@[reducible] def Kind.denote : Kind → Type
  | .bv w => BitVec w
  | .bool => Bool
  | .num nat => Num nat

/-- The arithmetic operators on numbers. -/
inductive IntOp where
  | add
  | sub
  | mul
  | div
  | mod
  | min
  | max
  deriving DecidableEq

/-- The Lean operations (on `Int`, `/` and `%` round as `Int.ediv`, `Int.emod`; on `Nat`, `-`
stops at `0`). -/
def IntOp.eval : (nat : Bool) → IntOp → Num nat → Num nat → Num nat
  | false, .add => (· + ·)
  | false, .sub => (· - ·)
  | false, .mul => (· * ·)
  | false, .div => (· / ·)
  | false, .mod => (· % ·)
  | false, .min => (Min.min · ·)
  | false, .max => (Max.max · ·)
  | true, .add => (· + ·)
  | true, .sub => (· - ·)
  | true, .mul => (· * ·)
  | true, .div => (· / ·)
  | true, .mod => (· % ·)
  | true, .min => (Min.min · ·)
  | true, .max => (Max.max · ·)

/-- The comparisons of integers. -/
inductive CmpOp where
  | lt
  | le
  | eq
  deriving DecidableEq

/-- The comparisons, decided. -/
def CmpOp.eval : (nat : Bool) → CmpOp → Num nat → Num nat → Bool
  | false, .lt => fun x y => decide (x < y)
  | false, .le => fun x y => decide (x ≤ y)
  | false, .eq => fun x y => decide (x = y)
  | true, .lt => fun x y => decide (x < y)
  | true, .le => fun x y => decide (x ≤ y)
  | true, .eq => fun x y => decide (x = y)

/-- The unary operators of `BVUnOp` that BTOR2 has: `reverse`, `clz` and `cpop` are not
reflected. -/
inductive UnOp where
  | not
  | rotateLeft (n : Nat)
  | rotateRight (n : Nat)
  deriving DecidableEq

/-- `BVUnOp.eval`'s right-hand sides. -/
def UnOp.eval : UnOp → BitVec w → BitVec w
  | .not => (~~~ ·)
  | .rotateLeft n => (BitVec.rotateLeft · n)
  | .rotateRight n => (BitVec.rotateRight · n)

/-- A term over the packed state (width `nS`) and the packed input (width `nI`). -/
inductive Term (nS nI : Nat) : Kind → Type where
  | state : Term nS nI (.bv nS)
  | input : Term nS nI (.bv nI)
  | const (v : BitVec w) : Term nS nI (.bv w)
  | extract (start len : Nat) (x : Term nS nI (.bv w)) : Term nS nI (.bv len)
  | bin (x : Term nS nI (.bv w)) (op : BVBinOp) (y : Term nS nI (.bv w)) : Term nS nI (.bv w)
  | un (op : UnOp) (x : Term nS nI (.bv w)) : Term nS nI (.bv w)
  | append (x : Term nS nI (.bv l)) (y : Term nS nI (.bv r)) (h : w = l + r) : Term nS nI (.bv w)
  | replicate (n : Nat) (x : Term nS nI (.bv w)) (h : w' = w * n) : Term nS nI (.bv w')
  | shiftLeft (x : Term nS nI (.bv m)) (y : Term nS nI (.bv n)) : Term nS nI (.bv m)
  | shiftRight (x : Term nS nI (.bv m)) (y : Term nS nI (.bv n)) : Term nS nI (.bv m)
  | arithShiftRight (x : Term nS nI (.bv m)) (y : Term nS nI (.bv n)) : Term nS nI (.bv m)
  /-- `bif c then t else e`, at either kind. -/
  | ite (c : Term nS nI .bool) (t e : Term nS nI ty) : Term nS nI ty
  | bconst (b : Bool) : Term nS nI .bool
  | not (x : Term nS nI .bool) : Term nS nI .bool
  /-- `&&`, `^^`, `==` and `||` on `Bool`. -/
  | gate (g : Gate) (x y : Term nS nI .bool) : Term nS nI .bool
  /-- `x == y` on bit-vectors. -/
  | eq (x y : Term nS nI (.bv w)) : Term nS nI .bool
  | ult (x y : Term nS nI (.bv w)) : Term nS nI .bool
  | getLsbD (x : Term nS nI (.bv w)) (k : Nat) : Term nS nI .bool
  /-- `x.toInt`. -/
  | toInt (x : Term nS nI (.bv w)) : Term nS nI (.num false)
  /-- `x.toNat`. -/
  | toNat (x : Term nS nI (.bv w)) : Term nS nI (.num true)
  /-- `(x : Int)`. -/
  | cast (x : Term nS nI (.num true)) : Term nS nI (.num false)
  | nconst (v : Nat) : Term nS nI (.num true)
  | iconst (v : Int) : Term nS nI (.num false)
  | ibin (x : Term nS nI (.num nat)) (op : IntOp) (y : Term nS nI (.num nat)) :
      Term nS nI (.num nat)
  | ineg (x : Term nS nI (.num false)) : Term nS nI (.num false)
  /-- `BitVec.ofInt w x`. -/
  | ofInt (w : Nat) (x : Term nS nI (.num false)) : Term nS nI (.bv w)
  /-- `BitVec.ofNat w x`. -/
  | ofNat (w : Nat) (x : Term nS nI (.num true)) : Term nS nI (.bv w)
  | icmp (op : CmpOp) (x y : Term nS nI (.num nat)) : Term nS nI .bool
  /-- `t`, a node that `Term.blast` builds once however often it occurs: `Reify` gives each node of
  the normal form its own `id`. -/
  | share (id : Nat) (t : Term nS nI ty) : Term nS nI ty

deriving instance DecidableEq for Term

/-- The semantics. Each right-hand side is the Lean operation `bv_normalize` leaves in a term, so
`Term.eval s i t ≡ body` is definitional. It is written with `Term.rec` rather than by structural
recursion: the kernel checks the reflection lemma of every design by unfolding this definition
over the whole term, and a `brecOn` definition costs it an order of magnitude more there. Nothing
evaluates it at run time, so it is not compiled. -/
noncomputable def Term.eval {ty : Kind} (s : BitVec nS) (i : BitVec nI) (t : Term nS nI ty) :
    ty.denote :=
  @Term.rec nS nI (fun ty _ => ty.denote) s i (fun v => v)
    (fun start len _ x => BitVec.extractLsb' start len x)
    (fun _ op _ x y => op.eval x y)
    (fun op _ x => op.eval x)
    (fun _ _ h x y => h ▸ (x ++ y))
    (fun n _ h x => h ▸ BitVec.replicate n x)
    (fun _ _ x y => x <<< y)
    (fun _ _ x y => x >>> y)
    (fun _ _ x y => BitVec.sshiftRight' x y)
    (fun _ _ _ c t e => bif c then t else e)
    (fun b => b)
    (fun _ x => !x)
    (fun g _ _ x y => g.eval x y)
    (fun _ _ x y => x == y)
    (fun _ _ x y => BitVec.ult x y)
    (fun _ k x => x.getLsbD k)
    (fun _ x => x.toInt)
    (fun _ x => x.toNat)
    (fun _ x => (x : Int))
    (fun v => v)
    (fun v => v)
    (fun {nat} _ op _ x y => op.eval nat x y)
    (fun _ x => -x)
    (fun w _ x => BitVec.ofInt w x)
    (fun w _ x => BitVec.ofNat w x)
    (fun {nat} op _ _ x y => op.eval nat x y)
    (fun _ _ x => x)
    ty t

/-- A reflected machine: a constant reset, the next-state word, the bad bit `¬ G`, the
constraint bit `A`, and the bits of the atoms of an LTL property. -/
structure Netlist (nS nI : Nat) where
  init : BitVec nS
  next : Term nS nI (.bv nS)
  bad : Term nS nI .bool
  constr : Term nS nI .bool
  atoms : List (Term nS nI .bool)

namespace Netlist

/-- The machine over bit-vectors that a netlist denotes. -/
noncomputable def toMachine (N : Netlist nS nI) : Machine (BitVec nS) (BitVec nI) where
  init := N.init
  next s i := N.next.eval s i

/-- The bad bit is false in every cycle up to which the constraint bit has been true. -/
def Obeys (N : Netlist nS nI) : Prop :=
  N.toMachine.AlwaysUnder (fun s i => N.constr.eval s i = true) (fun s i => N.bad.eval s i = false)

end Netlist

end MCHammer.Machine
