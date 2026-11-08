module

public import MCHammer.Smv.Bits
public import MCHammer.Smv.Reduce
public import MCHammer.Smv.Tableau

@[expose] public section

/-!
# Translating programs to AIGER

`Smv.toAiger P` is a circuit that is safe and live only if the program `P` satisfies its
invariant and LTL specifications (`Program.correct_of_isSafe_and_isLive`): the translation
(`Program.translate`, which reads no assignment) of the constraints `init`, `invar`, and `trans`
of the reduced program `P.reduced` (`Smv/Reduce`). Every name of the program has a storage `Enc`:
its value is `lo` plus a code of `width` bits, where `lo` is the smallest value of its type
(`Ty.bounds`) and `width` the number of bits of the largest code. Booleans are one bit, and a
name of type `integer` fails the layout check. The bits of a name are held as follows:

* a *free* name, which no transition constraint reads in the next state (an
  `IVAR`, typically), is held in inputs;
* every other name is held in latches. Its next value is the value of the
  transition constraint that defines it (`Expr.defines`) when that is the only
  one and reads in the next state only names without one; then the definition
  is built into the latches as the code of its value (`Expr.mkSplitCode`),
  together with a literal saying that the value has a code, and is not a
  constraint. Otherwise the next value is held in inputs, the *next inputs* of
  the name. A name's latches reset to the code of `c` when every initial state
  gives the name the value `c` and `c` has a code, and are uninitialized
  otherwise (AIGER 1.9 resets, so no extra cycle initializes latches). The
  value `c` is found (`Program.initValues`) from an `init` conjunct `x = e`
  (`Expr.pins`) whose `e` folds to `c` after the values found from earlier
  conjuncts are substituted into it, as `smvtoaig` substitutes initial values. An
  `init` constraint that the reset values make true is not a constraint.

The constraints are the domains of the names' types (`domLit`, true where
every code is a value), the `invar` constraints, `first → init`,
`stop ∨ trans`, and `stop ∨ fits` for every built-in definition, where `trans`
reads the next state through the next inputs and the codes of the built-in
definitions. A trace may end in a state without a successor by setting the
`stop` input in its last step: the `stopped` latch records it and the
constraint `¬ stopped` rules out a further step.

Every invariant specification gives a bad literal and every fairness
condition a fairness literal. Every LTL specification `φ` gives a justice
property for a tableau of `¬ φ` in negation normal form (`Nnf`): one guess
input and one latch holding its previous value per temporal node, a
constraint `prev → prediction` per temporal node, and as justice literals
"`¬ φ` held initially" (`(first ∧ ¬ φ) ∨ hold`, which the `hold` latch keeps)
and one acceptance literal per until node.

`Program.layout` places the variables once, in arrays indexed by name:
inputs are the bits of the free names, the next inputs, the guesses, and
`stop`; latches are `first`, the bits of the other names, `stopped`, the
previous guesses, and one `hold` per LTL specification; AND gates follow from
`base` on. What each variable holds is an `Atom`, and `Layout.valid` checks
that the literals of the layout are the variables of their atoms, so the
proofs read the layout through the check only: the layout is computed by
untrusted code, and a circuit whose layout fails the check, which does not
happen, is unsafe and not live.
-/

namespace MCHammer
namespace Smv

open Aiger Aig

/-! ## Storage of types -/

/-- The number of bits of `n`. -/
def natWidth (n : Nat) : Nat := (natBits n).length

/-- The storage of a type: codes of the values from its smallest one. -/
def Ty.enc (t : Ty) : Enc := ⟨t.bounds.1, natWidth (t.bounds.2 - t.bounds.1).toNat⟩

/-- The storage of a name. -/
def Program.enc (P : Program) (x : Name) : Enc := (P.typeOf x).enc

/-- `lo + code ≤ hi`, or true when every code is at most `hi`. -/
def rangeLit (lo hi : Int) (code : List Lit) : StateM Aig Lit :=
  if hi < lo then pure 0
  else if hi - lo + 1 = 2 ^ code.length then pure 1
  else ltBits code (natBits (hi - lo + 1).toNat) 0

/-- `lo + code` is one of `values`. -/
def memLit (lo : Int) (code : List Lit) : List Int → StateM Aig Lit
  | [] => pure 0
  | v :: values => do
      let r ← memLit lo code values
      let e ← if lo ≤ v then eqBits code (natBits (v - lo).toNat) else pure 0
      mkOr e r

/-- The code `code` of the storage of `t` is the code of a value of `t`. -/
def domLit (t : Ty) (code : List Lit) : StateM Aig Lit :=
  match t with
  | .enum values =>
      if contiguous values then rangeLit t.bounds.1 t.bounds.2 code
      else memLit t.bounds.1 code values
  | .integer => pure 1
  | _ => rangeLit t.bounds.1 t.bounds.2 code

/-- `c` for a value `c` with a code in the storage `enc`. -/
def Enc.fitting (enc : Enc) : Option Int → Option Int
  | some c => if enc.lo ≤ c ∧ c < enc.lo + 2 ^ enc.width then some c else none
  | none => none

/-! ## Initial values -/

/-- The value of name `x` in `a`, if known. -/
@[inline] def known (a : Array (Option Int)) (x : Name) : Option Int := a[x]?.join

/-- One pass over the pins `x = e`, in order: a name without a value gets the
constant that `e` folds to once the names with values are replaced by them,
which substitutes initial values into later initial values as `smvtoaig`
does. -/
def initPass (pins : List (Name × Expr)) (a : Array (Option Int)) : Array (Option Int) :=
  pins.foldl (fun a p => if (known a p.1).isSome then a else
    match p.2.constUnder (known a) with
    | some c => a.setIfInBounds p.1 (some c)
    | none => a) a

/-- The values that every initial state gives names, by name, where the pins
determine them. -/
def Program.initValues (P : Program) : Array (Option Int) :=
  let pins := P.init.flatMap Expr.pins
  initPass pins (.replicate (pins.foldl (fun n p => max n (p.1 + 1)) 0) none)

/-! ## Splitting definitions -/

/-- Add the names that an expression compares with constants to `acc`, each
once, visiting each shared subexpression once (`Expr.visit`). -/
def Expr.keyNames : List Name × ExprSet → Expr → List Name × ExprSet
  | (acc, s), .bin .eq (.var y) (.const _) | (acc, s), .bin .eq (.const _) (.var y) =>
      (if acc.contains y then acc else y :: acc, s)
  | s, e@(.un _ a) => e.visit e.small (a.keyNames ·) s
  | s, e@(.bin _ l r) => e.visit e.small (fun s => r.keyNames (l.keyNames s)) s
  | s, e@(.ite c t f) =>
      e.visit (c.small && t.small) (fun s => f.keyNames (t.keyNames (c.keyNames s))) s
  | s, _ => s

/-- Add the names that the conditions of a definition compare with constants
to `acc`, each once. -/
def Expr.defKeyNames : List Name × ExprSet → Expr → List Name × ExprSet
  | s, .ite c t e => e.defKeyNames (t.defKeyNames (c.keyNames s))
  | s, _ => s

/-- The names over whose code bits a definition is split: for a definition
with at least 8 branches, up to 4 names that its conditions compare with
constants, the last compared first. Splitting turns a table into a
multiplexer tree over the bits of the names it is indexed by, which rIC3
solves far faster than a chain of `case` branches. A table grouped by `state`
(`groupTable`) with rows over `input` is split over `input` first: for each
input, the states with the same row then share multiplexers. -/
def Expr.splitNames (d : Expr) : List Name :=
  if 8 ≤ d.branches then (d.defKeyNames ([], {})).1.take 4 else []

/-! ## Layout -/

/-- The negations of the LTL specifications, in negation normal form. -/
def Program.negSpecs (P : Program) : List Nnf := P.ltlSpecs.map (·.toNnf true)

/-- What a variable of the circuit holds. -/
inductive Atom where
  | none
  /-- Bit `j` of the code of name `x`. -/
  | cur (x : Name) (j : Nat)
  /-- Bit `j` of the code of the next value of `x`. -/
  | next (x : Name) (j : Nat)
  /-- Guess `i` of the tableau of LTL specification `s`. -/
  | guess (s i : Nat)
  | stop
  | first
  | stopped
  /-- The previous value of guess `i` of specification `s`. -/
  | prev (s i : Nat)
  | hold (s : Nat)
  deriving DecidableEq

/-- How a name gets its next value. -/
inductive Next where
  /-- No transition constraint reads it in the next state: it is held in inputs. -/
  | free
  /-- From its next inputs. -/
  | input (bits : List Lit)
  /-- From transition constraint `i`, which defines it. -/
  | defn (i : Nat)

/-- The storage, the literals, and the next value of a name. -/
structure Store where
  enc : Enc
  cur : List Lit
  next : Next

/-- The variables of the circuit of a program. -/
structure Layout where
  /-- What every variable holds; variable `0` is the constant. -/
  atoms : Array Atom
  /-- Variables `1, …, inputs` are inputs, the others latches. -/
  inputs : Nat
  /-- By name. -/
  stores : Array (Option Store)
  /-- By LTL specification. -/
  guesses : Array (Array Lit)
  prevs : Array (Array Lit)
  holds : Array Lit
  first : Lit
  stop : Lit
  stopped : Lit

namespace Layout

variable (lay : Layout)

/-- The last latch variable. -/
def base : Nat := lay.atoms.size - 1

/-- The storage of name `x`, if it is stored. -/
def store (x : Name) : Option Store := lay.stores[x]?.join

/-- The value of a name in the current state. -/
def cur (x : Name) : SVal :=
  match lay.store x with
  | some st => ⟨st.enc.lo, st.cur⟩
  | none => ⟨0, []⟩

/-- The value of a name in its next inputs. -/
def nxtIn (x : Name) : SVal :=
  match lay.store x with
  | some ⟨enc, _, .input bits⟩ => ⟨enc.lo, bits⟩
  | _ => ⟨0, []⟩

/-- The literals of `Atom.guess s i`, `Atom.prev s i`, and `Atom.hold s`, `0` if none. -/
def guess (s i : Nat) : Lit := ((lay.guesses[s]?).bind (·[i]?)).getD 0

def prev (s i : Nat) : Lit := ((lay.prevs[s]?).bind (·[i]?)).getD 0
def hold (s : Nat) : Lit := lay.holds[s]?.getD 0

/-- What variable `v` holds. -/
def atomAt (v : Nat) : Atom := lay.atoms[v]?.getD .none

/-! ## The check of the layout -/

/-- `l` is the positive literal of a variable that holds `a`. -/
def isAt (l : Lit) (a : Atom) : Bool := l % 2 == 0 && l / 2 != 0 && lay.atoms[l / 2]? == some a

/-- Every literal `bits[j]` is at `atom j`. -/
def bitsAt (bits : List Lit) (atom : Nat → Atom) : Bool :=
  bits.zipIdx.all fun p => lay.isAt p.1 (atom p.2)

/-- The next value of `x` is held in next inputs. -/
def isInput (x : Name) : Bool :=
  match lay.store x with
  | some ⟨_, _, .input _⟩ => true
  | _ => false

/-- `x` is held in latches. -/
def hasNext (x : Name) : Bool :=
  match lay.store x with
  | some ⟨_, _, .free⟩ | none => false
  | _ => true

/-- The storage of name `x`: its type's, its bits, and how it gets its next
value. A definition reads in the next state only names with next inputs. A type is finite. -/
def storeOk (P : Program) (x : Name) (st : Store) : Bool :=
  st.enc == (P.typeOf x).enc && st.cur.length == st.enc.width && lay.bitsAt st.cur (.cur x) &&
    P.typeOf x != .integer && match st.next with
    | .free => true
    | .input bits => bits.length == st.enc.width && lay.bitsAt bits (.next x)
    | .defn i => match P.trans[i]? with
      | some d => d.defines x && (d.foldReadsSeen (fun ok y => ok && lay.isInput y) (true, ∅)).1
      | none => false

/-- The guesses and previous guesses of LTL specification `s`, whose tableau
has `n` guesses, and its `hold` latch. -/
def specOk (s n : Nat) : Bool :=
  (lay.guesses.getD s #[]).size == n && lay.bitsAt (lay.guesses.getD s #[]).toList (.guess s) &&
    (lay.prevs.getD s #[]).size == n && lay.bitsAt (lay.prevs.getD s #[]).toList (.prev s) &&
    lay.isAt (lay.hold s) (.hold s)

/-- What a latch may hold: the bits of a name held in latches, `first`,
`stopped`, and the previous guesses and `hold` of a specification. -/
def latchOk (P : Program) : Atom → Bool
  | .cur x _ => lay.hasNext x
  | .none | .first | .stopped => true
  | .prev s _ | .hold s => decide (s < P.ltlSpecs.length)
  | _ => false

/-- The layout stores every name, latches every name read in the next state,
and its literals are the variables of their atoms; `names` and `nexts` are
`P.names` and `P.nextNames`, which `toAiger` computes once. -/
def valid (P : Program) (names : List Name := P.names) (nexts : List Name := P.nextNames) : Bool :=
  lay.inputs < lay.atoms.size && names.all (fun x => (lay.store x).isSome) &&
    nexts.all lay.hasNext &&
    (List.range lay.stores.size).all (fun x => match lay.store x with
      | some st => lay.storeOk P x st
      | none => true) &&
    P.negSpecs.zipIdx.all (fun p => lay.specOk p.2 p.1.count) &&
    lay.isAt lay.first .first && lay.isAt lay.stop .stop && lay.isAt lay.stopped .stopped &&
    (List.range (lay.base - lay.inputs)).all fun i =>
      lay.latchOk P (lay.atomAt (lay.inputs + 1 + i))

end Layout

/-! ## Placing the variables -/

/-- Variables for `as` after those of `atoms`. -/
def place (atoms : Array Atom) (as : List Atom) : List Lit × Array Atom :=
  (as.zipIdx.map fun p => 2 * (atoms.size + p.2), atoms ++ as.toArray)

/-- The layout of the circuit of `P`, which `Layout.valid` checks, from the
names `P.names` and those read in the next state, `P.nextNames`. -/
def Program.layout (P : Program) (names : List Name := P.names) (nexts : List Name := P.nextNames) :
    Layout := Id.run do
  let bound := names.foldl (fun n x => max n (x + 1)) 0
  let isNext := nexts.foldl (fun a x => a.setIfInBounds x true) (Array.replicate bound false)
  -- The transition constraints that define each name.
  let defsBy := P.trans.zipIdx.foldl (fun a p => match p.1.defTarget? with
    | some x => a.modify x (p.2 :: ·)
    | none => a) (Array.replicate bound ([] : List Nat))
  let candidate (x : Name) : Option Nat := match defsBy[x]? with
    | some [i] => some i
    | _ => none
  -- The only definition of `x`, if it reads in the next state only names without one.
  let det (x : Name) : Option Nat := (candidate x).bind fun i => (P.trans[i]?).bind fun d =>
    if (d.foldReadsSeen (fun ok y => ok && (candidate y).isNone) (true, ∅)).1 then some i else none
  let free := names.filter fun x => !isNext.getD x false
  let state := names.filter fun x => isNext.getD x false
  let specs := P.negSpecs
  let mut atoms : Array Atom := #[.none]
  let mut stores : Array (Option Store) := .replicate bound none
  for x in free do
    let enc := P.enc x
    let (bits, a) := place atoms ((List.range enc.width).map (.cur x))
    atoms := a
    stores := stores.setIfInBounds x (some ⟨enc, bits, .free⟩)
  let mut next : Array Next := .replicate bound .free
  for x in state do
    match det x with
    | some i => next := next.setIfInBounds x (.defn i)
    | none =>
      let (bits, a) := place atoms ((List.range (P.enc x).width).map (.next x))
      atoms := a
      next := next.setIfInBounds x (.input bits)
  let mut guesses : Array (Array Lit) := #[]
  for (φ, s) in specs.zipIdx do
    let (bits, a) := place atoms ((List.range φ.count).map (.guess s))
    atoms := a
    guesses := guesses.push bits.toArray
  let stop := 2 * atoms.size
  atoms := atoms.push .stop
  let inputs := atoms.size - 1
  let first := 2 * atoms.size
  atoms := atoms.push .first
  for x in state do
    let enc := P.enc x
    let (bits, a) := place atoms ((List.range enc.width).map (.cur x))
    atoms := a
    stores := stores.setIfInBounds x (some ⟨enc, bits, next.getD x .free⟩)
  let stopped := 2 * atoms.size
  atoms := atoms.push .stopped
  let mut prevs : Array (Array Lit) := #[]
  for (φ, s) in specs.zipIdx do
    let (bits, a) := place atoms ((List.range φ.count).map (.prev s))
    atoms := a
    prevs := prevs.push bits.toArray
  let (holds, a) := place atoms ((List.range specs.length).map .hold)
  atoms := a
  return { atoms, inputs, stores, guesses, prevs, holds := holds.toArray, first, stop, stopped }

/-! ## Building -/

/-- The literals of the circuit of a program: by name, the code of the next
value of a name that a transition constraint defines and whether it has one
(`([], 1)` for other names); the constraints, bad and fairness literals; and
per LTL specification its first justice literal and its acceptance literals. -/
structure Built where
  nexts : Array (List Lit × Lit)
  constraints : List Lit
  bad : List Lit
  fairness : List Lit
  specs : List (Lit × List Lit)

namespace Layout

variable (lay : Layout) (P : Program)

/-- The code of the next value of `x` when a transition constraint defines it. -/
def nextCode (x : Name) : StateM Aig (List Lit × Lit) :=
  match lay.store x with
  | some ⟨enc, _, .defn i⟩ => match P.trans[i]? with
    | some d => Expr.mkSplitCode enc lay.cur lay.nxtIn d.splitNames d
    | none => pure ([], 1)
  | _ => pure ([], 1)

/-- The value of a name in the next state: its next inputs or the code of its
definition in `nexts`. -/
def nxt (nexts : Array (List Lit × Lit)) (x : Name) : SVal :=
  match lay.store x with
  | some ⟨enc, _, .defn _⟩ => ⟨enc.lo, (nexts.getD x default).1⟩
  | _ => lay.nxtIn x

/-- The reset value of a name held in latches: the value with a code that
every initial state gives it, by `init`. -/
def resetValue (init : Array (Option Int)) (x : Name) : Option Int :=
  if lay.hasNext x then (P.enc x).fitting (known init x) else none

/-- An `init` constraint that the reset values make true. -/
def initDone (reset : Name → Option Int) (e : Expr) : Bool :=
  match e.constUnder reset with
  | some c => c != 0
  | none => false

/-- The transition constraints that no latch builds in. -/
def transRest : List Expr :=
  let defined := lay.stores.foldl (fun a o => match o with
    | some ⟨_, _, .defn i⟩ => a.setIfInBounds i true
    | _ => a) (Array.replicate P.trans.length false)
  (P.trans.zipIdx.filter fun p => !defined.getD p.2 false).map Prod.fst

/-- The gates of the circuit and its literals, where `init` holds the initial
values of names and `names` is `P.names`. -/
def build (init : Array (Option Int)) (names : List Name := P.names) : StateM Aig Built := do
  let cur := lay.cur
  let nexts := (← (List.range lay.stores.size).mapM (lay.nextCode P)).toArray
  let domain ← names.mapM fun x => domLit (P.typeOf x) (cur x).bits
  let invar ← P.invar.mapM (·.mkLit cur cur)
  let initRest := P.init.filter fun e => !initDone (lay.resetValue P init) e
  let inits ← initRest.mapM fun e => do mkOr (neg lay.first) (← e.mkLit cur cur)
  let trans ← (lay.transRest P).mapM fun e => do mkOr lay.stop (← e.mkLit cur (lay.nxt nexts))
  let oks ← nexts.toList.mapM fun r => mkOr lay.stop r.2
  let bad ← P.invarSpecs.mapM fun p => do return neg (← p.mkLit cur cur)
  let fairness ← P.fairness.mapM (·.mkLit cur cur)
  let specs ← P.negSpecs.zipIdx.mapM fun p => do
    let (v, cs, as) ← Nnf.tableau (·.mkLit cur cur) (lay.guess p.2) (lay.prev p.2) 0 p.1
    let g ← mkOr (← mkAnd lay.first v) (lay.hold p.2)
    return (g, cs, as)
  let constraints :=
    domain ++ invar ++ inits ++ trans ++ oks ++ neg lay.stopped :: specs.flatMap (·.2.1)
  return ⟨nexts, constraints.filter (· != 1), bad, fairness, specs.map fun sp => (sp.1, sp.2.2)⟩

/-- The next-state literal of a latch that holds `a`. -/
def latchNext (b : Built) : Atom → Lit
  | .cur x j => (lay.nxt b.nexts x).bits.getD j 0
  | .stopped => lay.stop
  | .prev s i => lay.guess s i
  | .hold s => (b.specs.getD s default).1
  | _ => 0

/-- The reset literal of latch `self` that holds `a`: the reset value's bit
for the bits of a name, `self` (uninitialized) if it has none. -/
def latchReset (init : Array (Option Int)) (self : Lit) : Atom → Lit
  | .first => 1
  | .cur x j => match lay.resetValue P init x with
    | some c => constLit ((c - (P.enc x).lo).toNat.testBit j)
    | none => self
  | _ => 0

/-- The latch of variable `v`. -/
def latchAt (init : Array (Option Int)) (b : Built) (v : Nat) : Latch :=
  ⟨2 * v, lay.latchNext b (lay.atomAt v), lay.latchReset P init (2 * v) (lay.atomAt v)⟩

end Layout

/-- The circuit of layout `lay` with gates `aig` and literals `b`. -/
def Layout.circuit (lay : Layout) (P : Program) (init : Array (Option Int)) (b : Built)
    (aig : Aig) : Circuit where
  maxVar := aig.base + aig.gates.size
  inputs := ((List.range lay.inputs).map fun i => 2 * (i + 1)).toArray
  latches := ((List.range (lay.base - lay.inputs)).map fun i =>
    lay.latchAt P init b (lay.inputs + 1 + i)).toArray
  ands := aig.andGates
  bad := b.bad.toArray
  constraints := b.constraints.toArray
  justice := (b.specs.map fun sp => (sp.1 :: sp.2).toArray).toArray
  fairness := b.fairness.toArray

/-- The circuit of a program whose layout fails its check: unsafe and not live
when the program has specifications. -/
def failed (P : Program) : Circuit where
  maxVar := 0
  bad := (P.invarSpecs.map fun _ => 1).toArray
  justice := (P.ltlSpecs.map fun _ => #[1]).toArray

/-- The circuit of the constraints of `P`, whose safety and liveness imply the
correctness of `P` without its assignments. -/
def Program.translate (P : Program) : Circuit :=
  let names := P.names
  let nexts := P.nextNames
  let lay := P.layout names nexts
  let init := P.initValues
  let p := lay.build P init names { base := lay.base }
  if lay.valid P names nexts && p.2.ordered then lay.circuit P init p.1 p.2 else failed P

/-- The circuit whose safety and liveness imply the correctness of `P`. -/
def toAiger (P : Program) : Circuit := P.reduced.translate

end Smv
end MCHammer
