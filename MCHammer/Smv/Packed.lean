module

public import MCHammer.Smv.Shared
public import MCHammer.Aiger.Packed

@[expose] public section

/-!
# Packed programs

`load_smv` writes a program into its term as `PackedProgram.decode p`. The
expressions, the right sides of assignments, and the LTL formulas of `p` are
node tables (`Aiger.Packed`) whose nodes refer only to earlier nodes of their
table or of the expression table; a node is a tag of `tagBits` bits and three
fields of `width` bits. The declarations and the names are plain fields, so
that the projections the elaborator and the kernel reduce, such as
`P.spec "name"`, decode no expression.

`decode` is the meaning of a packed value and is total: a reference to a node
that is not before it reads `default`. It builds one object per node, so the
program it returns shares every node among its uses, as the walks over
expressions need (`Smv.Shared`). `encode` is untrusted, like the reader: it
writes every distinct expression and right side once.
-/

namespace MCHammer
namespace Smv

open Aiger (Packed field0 field1 field2)

/-- A program whose expressions, right sides, and formulas are node tables. -/
structure PackedProgram where
  vars : List (Name × Ty)
  ivars : List (Name × Ty)
  width : Nat
  /-- Expressions: `const` (field 1, zigzag-coded), `var`, `next` (the name),
  `un` and `bin` (the operator, then the operands), `ite`; tags in constructor
  order. -/
  exprs : Packed
  /-- The expressions of the sets of `choices`. -/
  members : Packed
  /-- Right sides: `expr`, `set` (the first member and their number), `ite`. -/
  choices : Packed
  /-- LTL formulas: `atom` (an expression), then the operators. -/
  ltls : Packed
  /-- Assignments: the kind as tag, the name, and the right side. -/
  assigns : Packed
  init : Packed
  invar : Packed
  trans : Packed
  fairness : Packed
  invarSpecs : Packed
  ltlSpecs : Packed
  specNames : List (String × Spec)
  symbols : List (String × Int)
  idents : List String
  deriving BEq

namespace PackedProgram

/-- The bits of a node's tag. -/
def tagBits : Nat := 4

/-- The integer that `n` codes: `2k` codes `k` and `2k + 1` codes `-(k + 1)`. -/
def unzigzag (n : Nat) : Int := if n % 2 = 0 then n / 2 else -((n + 1) / 2 : Nat)

/-- The three fields of a node. -/
def fields (w entry : Nat) : Nat × Nat × Nat :=
  let f := entry >>> tagBits
  (field0 w f, field1 w f, field2 w f)

/-- The values of the nodes of `table`, each built by `node` from the values
before it. -/
def build (stride : Nat) (node : Array α → Nat → α) (table : Packed) : Array α :=
  (table.toList stride id).foldl (fun xs entry => xs.push (node xs entry)) #[]

/-- The values that the entries of `refs` index in `xs`. -/
def refs [Inhabited α] (w : Nat) (xs : Array α) (refs : Packed) : List α :=
  refs.toList w (xs.getD · default)

/-- The expression of a node of the expression table. -/
def exprNode (w : Nat) (xs : Array Expr) (entry : Nat) : Expr :=
  let (a, b, c) := fields w entry
  match entry % 2 ^ tagBits with
  | 0 => .const (unzigzag a)
  | 1 => .var a
  | 2 => .next a
  | 3 => .un (.ofNat a) (xs.getD b default)
  | 4 => .bin (.ofNat a) (xs.getD b default) (xs.getD c default)
  | _ => .ite (xs.getD a default) (xs.getD b default) (xs.getD c default)

/-- The right side of a node of the right-side table. -/
def choiceNode (w : Nat) (exprs members : Array Expr) (xs : Array Choice) (entry : Nat) :
    Choice :=
  let (a, b, c) := fields w entry
  match entry % 2 ^ tagBits with
  | 0 => .expr (exprs.getD a default)
  | 1 => .set (members.extract a (a + b)).toList
  | _ => .ite (exprs.getD a default) (xs.getD b default) (xs.getD c default)

/-- The formula of a node of the formula table. -/
def ltlNode (w : Nat) (exprs : Array Expr) (xs : Array Ltl) (entry : Nat) : Ltl :=
  let (a, b, _) := fields w entry
  let l := xs.getD a default
  let r := xs.getD b default
  match entry % 2 ^ tagBits with
  | 0 => .atom (exprs.getD a default)
  | 1 => .not l
  | 2 => .and l r
  | 3 => .or l r
  | 4 => .implies l r
  | 5 => .iff l r
  | 6 => .next l
  | 7 => .eventually l
  | 8 => .always l
  | 9 => .until l r
  | _ => .release l r

/-- The assignment of a node of the assignment table. -/
def assignNode (w : Nat) (choices : Array Choice) (entry : Nat) : Assign :=
  let (a, b, _) := fields w entry
  { kind := .ofNat (entry % 2 ^ tagBits), var := a, rhs := choices.getD b default }

/-- The program that `p` packs. -/
def decode (p : PackedProgram) : Program :=
  let w := p.width
  let stride := tagBits + 3 * w
  let exprs := build stride (exprNode w) p.exprs
  let members : Array Expr := ⟨refs w exprs p.members⟩
  let choices := build stride (choiceNode w exprs members) p.choices
  let ltls := build stride (ltlNode w exprs) p.ltls
  { vars := p.vars, ivars := p.ivars
    assigns := p.assigns.toList stride (assignNode w choices)
    init := refs w exprs p.init, invar := refs w exprs p.invar, trans := refs w exprs p.trans
    fairness := refs w exprs p.fairness, invarSpecs := refs w exprs p.invarSpecs
    ltlSpecs := refs w ltls p.ltlSpecs
    specNames := p.specNames, symbols := p.symbols, idents := p.idents }

/-! ## Encoding (untrusted) -/

/-- A node of a table: a tag and three fields. -/
structure Node where
  tag : Nat
  a : Nat := 0
  b : Nat := 0
  c : Nat := 0
  deriving BEq, Hashable

/-- Distinct nodes, numbered in order. -/
structure Table where
  nodes : Array Node := #[]
  index : Std.HashMap Node Nat := {}

/-- The number of `n`, added if it is new. -/
def Table.add (t : Table) (n : Node) : Nat × Table :=
  match t.index[n]? with
  | some i => (i, t)
  | none => (t.nodes.size, { nodes := t.nodes.push n, index := t.index.insert n t.nodes.size })

/-- The tables written so far. -/
structure Encoder where
  /-- The nodes of the distinct expressions, and their numbers. -/
  exprs : Array Node := #[]
  seen : Std.HashMap ExprKey Nat := {}
  members : Array Nat := #[]
  choices : Table := {}
  ltls : Array Node := #[]

abbrev EncodeM := StateM Encoder

/-- The code of `v` (`unzigzag`). -/
def zigzag (v : Int) : Nat := if 0 ≤ v then 2 * v.toNat else 2 * (-v).toNat - 1

/-- The number of an expression, written once. -/
partial def expr (e : Expr) : EncodeM Nat := do
  if let some i := (← get).seen[(⟨e⟩ : ExprKey)]? then return i
  let node : Node ← match e with
    | .const v => pure { tag := 0, a := zigzag v }
    | .var x => pure { tag := 1, a := x }
    | .next x => pure { tag := 2, a := x }
    | .un op x => pure { tag := 3, a := op.ctorIdx, b := ← expr x }
    | .bin op l r => pure { tag := 4, a := op.ctorIdx, b := ← expr l, c := ← expr r }
    | .ite c t f => pure { tag := 5, a := ← expr c, b := ← expr t, c := ← expr f }
  modifyGet fun s =>
    (s.exprs.size, { s with exprs := s.exprs.push node, seen := s.seen.insert ⟨e⟩ s.exprs.size })

/-- The number of a right side's node, added if it is new. -/
def addChoice (n : Node) : EncodeM Nat :=
  modifyGet fun s => let (i, choices) := s.choices.add n; (i, { s with choices })

/-- The rows of the chain of `ite`s at the head of `c`, and its end. -/
def rows (c : Choice) : Array (Expr × Choice) × Choice := Id.run do
  let mut rows := #[]
  let mut c := c
  repeat
    match c with
    | .ite cond t e =>
        rows := rows.push (cond, t)
        c := e
    | _ => break
  return (rows, c)

/-- A right side; a `case` table along its rows, without recursion. -/
partial def choice : Choice → EncodeM Nat
  | .expr e => do addChoice { tag := 0, a := ← expr e }
  | .set es => do
      let is ← es.mapM expr
      let a ← modifyGet fun s => (s.members.size, { s with members := s.members ++ is })
      addChoice { tag := 1, a, b := is.length }
  | c@(.ite ..) => do
      let (rows, last) := rows c
      rows.foldrM (init := ← choice last) fun (cond, t) rest => do
        addChoice { tag := 2, a := ← expr cond, b := ← choice t, c := rest }

/-- The number of a formula. -/
partial def ltl (φ : Ltl) : EncodeM Nat := do
  let node : Node ← match φ with
    | .atom e => pure { tag := 0, a := ← expr e }
    | .not x | .next x | .eventually x | .always x => pure { tag := 0, a := ← ltl x }
    | .and l r | .or l r | .implies l r | .iff l r | .until l r | .release l r =>
        pure { tag := 0, a := ← ltl l, b := ← ltl r }
  modifyGet fun s => (s.ltls.size, { s with ltls := s.ltls.push { node with tag := φ.ctorIdx } })

/-- Pack `P`. -/
def encode (P : Program) : PackedProgram := Id.run do
  let ((assigns, init, invar, trans, fairness, invarSpecs, ltlSpecs), s) := (do
    let assigns ← P.assigns.mapM fun a => do
      pure ({ tag := a.kind.ctorIdx, a := a.var, b := ← choice a.rhs } : Node)
    return (assigns, ← P.init.mapM expr, ← P.invar.mapM expr, ← P.trans.mapM expr,
      ← P.fairness.mapM expr, ← P.invarSpecs.mapM expr, ← P.ltlSpecs.mapM ltl) : EncodeM _).run {}
  let lists := [init, invar, trans, fairness, invarSpecs, ltlSpecs, s.members.toList]
  let tables := [assigns.toArray, s.exprs, s.choices.nodes, s.ltls]
  let w := Aiger.bitWidth
    (lists.flatten.toArray ++ tables.toArray.flatten.flatMap fun n => #[n.a, n.b, n.c])
  let nodes (ns : Array Node) := Packed.encode (tagBits + 3 * w)
    (ns.map fun n => n.tag ||| (Aiger.packTriple w n.a n.b n.c <<< tagBits))
  let refs (is : List Nat) := Packed.encode w is.toArray
  { vars := P.vars, ivars := P.ivars, width := w
    exprs := nodes s.exprs, members := refs s.members.toList, choices := nodes s.choices.nodes
    ltls := nodes s.ltls, assigns := nodes assigns.toArray
    init := refs init, invar := refs invar, trans := refs trans, fairness := refs fairness
    invarSpecs := refs invarSpecs, ltlSpecs := refs ltlSpecs
    specNames := P.specNames, symbols := P.symbols, idents := P.idents }

end PackedProgram

end Smv
end MCHammer
