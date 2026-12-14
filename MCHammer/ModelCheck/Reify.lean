import MCHammer.Machine.Packable
import MCHammer.Machine.Term
import MCHammer.ModelCheck.Proof

import Lean

/-!
# Reflecting a Lean machine into reflected terms

`mc_hammer` on a goal about `m = Machine.mk init next` reflects it into a `Netlist`, whose circuit
(`Netlist.toCircuit`, `Netlist.toLiveCircuit`) rIC3 then checks; the guarantee `G`, the assumption
`A`, and the atoms of an LTL property read a cycle's state and input:

1. `packingOf` builds a `Packable` for the state and input types (`BitVec`, `Bool`, `Unit`, `Int`
   and `Nat` in intervals, products and structures of these) as an auxiliary definition; a
   structure retracts onto nested pairs, so its only proof is `rfl` by structure eta.
2. `Normalizer.run` unfolds the user's definitions and the packing with `dsimp`, then runs
   `bv_normalize`'s simp set with the projection-through-`ite` simprocs of the structures involved,
   on `pack (next (unpack s') (unpack i'))`, `decide (¬ G …)`, `decide (A …)`, and each atom.
3. `reify` walks the normal form into a quoted `Term`, memoised on the `Expr`, each node other
   than a leaf in a `Term.share` of its own id. The reset is a constant: the kernel's evaluator
   computes it (`Kernel.whnf`) and re-checks it by `decide`.
4. The netlist becomes a compiled auxiliary definition, and the reset lemma and the reflection
   lemmas of the next state, the bad and constraint bits, and the atoms, whose proofs are
   `Eq.refl` composed with the simp proofs, are added with asynchronous elaboration off
   (`addDeclSync`), so that a failed reflection is a kernel error here and never an axiom.

Untrusted: a wrong reflection fails the kernel check of the lemmas.

Every machine checked this way pays these reflection lemmas in the kernel, and simp normalises
its whole transition function first: the route suits small and medium machines.

Ported from hwlib's `MealyToBtor2.Impl.Reify`.
-/

public section

namespace MCHammer.Machine.Meta

open Lean Meta Std.Tactic.BVDecide Lean.Meta.Tactic.BVDecide

private def bitVecE (w : Nat) : Expr := mkApp (mkConst ``BitVec) (mkNatLit w)
private def tyBvE (w : Nat) : Expr := mkApp (mkConst ``Kind.bv) (mkNatLit w)

/-- The width of a `BitVec` type, with its width expression evaluated. -/
def bitVecWidth? (ty : Expr) : MetaM (Option Nat) := do
  let ty ← whnfR ty
  let_expr BitVec w := ty | return none
  if let some n ← getNatValue? w then return some n
  if let some n ← (Meta.evalNat w).run then return some n
  return (← whnfD w).nat?

/-! ## Packing -/

/-- A `Packable ty`, its width, the structures met on the way, and what `unpack` unfolds to. -/
structure Packing where
  width : Nat
  /-- The `Packable ty`: a constant once `packingDef` has added it. -/
  inst : Expr
  /-- The `Packable ty` as a closed term, for native evaluation. -/
  value : Expr := inst
  structs : Array Name := #[]
  /-- `unpack v` unfolded, as `dsimp` unfolds it: the combinators' `unpack` fields applied, with
  the extracts of the fields nested as the pairs are and the widths as literals. Building it
  here saves unfolding the packing for every body. -/
  unpacked : Expr → Expr := id
  /-- `pack x` and `valid x` unfolded likewise. Built here, they save `dsimp` unfolding the
  packing at every use, the largest part of a reflection. -/
  packed : Expr → Expr := id
  validOf : Expr → Expr := fun _ => mkConst ``Bool.true
  /-- The paths of the integer fields, whose packings keep only the values in their bounds. -/
  ints : Array String := #[]

/-- `BitVec.extractLsb' start len v` for `v : BitVec w`. -/
private def extractE (w start len : Nat) (v : Expr) : Expr :=
  mkApp4 (mkConst ``BitVec.extractLsb') (mkNatLit w) (mkNatLit start) (mkNatLit len) v

/-- The packing of a pair, first component in the low bits (`Packable.prod`). -/
private def prodPacking (α β : Expr) (p q : Packing) : Packing :=
  let width := q.width + p.width
  { width
    inst := mkApp4 (mkConst ``Packable.prod) α β p.inst q.inst
    structs := p.structs ++ q.structs
    unpacked := fun v => mkApp4 (mkConst ``Prod.mk [0, 0]) α β
      (p.unpacked (extractE width 0 p.width v)) (q.unpacked (extractE width p.width q.width v))
    packed := fun x => let (a, b) := parts x
      mkApp6 (mkConst ``HAppend.hAppend [0, 0, 0]) (bitVecE q.width) (bitVecE p.width)
        (bitVecE width) (mkApp2 (mkConst ``BitVec.instHAppendHAddNat) (mkNatLit q.width)
          (mkNatLit p.width)) (q.packed b) (p.packed a)
    -- `true && b` reduces to `b`
    validOf := fun x => let (a, b) := parts x
      match p.validOf a with
      | .const ``Bool.true _ => q.validOf b
      | va => mkApp2 (mkConst ``Bool.and) va (q.validOf b)
    ints := p.ints ++ q.ints }
where
  /-- The components of a pair, read off `Prod.mk` when it is one. -/
  parts (x : Expr) : Expr × Expr := match x with
    | .app (.app (.app (.app (.const ``Prod.mk _) _) _) a) b => (a, b)
    | x => (mkApp3 (mkConst ``Prod.fst [0, 0]) α β x, mkApp3 (mkConst ``Prod.snd [0, 0]) α β x)

/-- Nested pairs of the fields: `α₀ × (α₁ × (… × αₙ₋₁))`, `Unit` for no field. -/
private def nestPairs : List (Expr × Packing) → Expr × Packing
  | [] =>
    (mkConst ``Unit,
      { width := 0
        inst := mkConst ``Packable.unit
        unpacked := fun _ => mkConst ``Unit.unit
        packed := fun _ => mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 0) (mkNatLit 0) })
  | [(α, p)] => (α, p)
  | (α, p) :: rest =>
    let (β, q) := nestPairs rest
    (mkApp2 (mkConst ``Prod [0, 0]) α β, prodPacking α β p q)

/-- The `n` components of a nested pair built by `nestPairs`'s `unpacked`. -/
private def unpackedComponents : Nat → Expr → List Expr
  | 0, _ => []
  | 1, x => [x]
  | n + 1, x =>
    match x with
    | .app (.app (.app (.app (.const ``Prod.mk _) _) _) hd) tl => hd :: unpackedComponents n tl
    | x => [x]

/-- The nested pair of the given values. -/
private def mkNestedPair : List Expr → MetaM Expr
  | [] => pure (mkConst ``Unit.unit)
  | [x] => pure x
  | x :: xs => do mkAppM ``Prod.mk #[x, ← mkNestedPair xs]

/-- The `n` components of a nested pair. -/
private def nestedComponents : Nat → Expr → MetaM (List Expr)
  | 0, _ => pure []
  | 1, x => pure [x]
  | n + 1, x => do
    let hd ← mkAppM ``Prod.fst #[x]
    let tl ← mkAppM ``Prod.snd #[x]
    return hd :: (← nestedComponents n tl)

/-- A leaf's packing with `pack` and `valid` read off the definition of its `inst`. -/
private def leaf (p : Packing) : MetaM Packing := do
  let some e ← unfoldDefinition? p.inst | throwError "mc_hammer: cannot unfold {p.inst}"
  let_expr Packable.mk _ _ pack _ valid _ := (← whnfCore e)
    | throwError "mc_hammer: {p.inst} is not a `Packable.mk`"
  return { p with packed := (pack.beta #[·]), validOf := (valid.beta #[·]) }

/-- The fewest bits that hold `lo … hi`: unsigned when `nat`, otherwise in two's complement. -/
private def numWidth (nat : Bool) (lo hi : Int) : Nat := Id.run do
  let mut w := 0
  while !(if nat then hi < 2 ^ w else -((2 ^ w : Nat) : Int) ≤ 2 * lo && 2 * hi < 2 ^ w) do
    w := w + 1
  return w

/-- `some true` for `Nat`, `some false` for `Int`. -/
def numType? (ty : Expr) : Option Bool :=
  if ty.isConstOf ``Nat then some true else if ty.isConstOf ``Int then some false else none

/-- The `Packable` of a bit-representable type: `BitVec n`, `Bool`, `Unit`, `Int` in the interval
that `bounds` gives its path, products and structures of these. A structure is retracted onto the
nested pairs of its fields. The path of a field is that of the value it belongs to, a dot, and its
name (`fst`, `snd` for a pair); the path of the state itself is empty, that of the input `input`.
-/
partial def packingOf (bounds : List (String × Int × Int)) (path : String)
    (ty : Expr) : MetaM Packing := do
  let ty ← whnfR ty
  if let some nat := numType? ty then
    let what := if path.isEmpty then "state" else if path == "input" then "input" else s!"`{path}`"
    let some (_, lo, hi) := bounds.find? (·.1 == path)
      | throwError "mc_hammer: the {if nat then "`Nat`" else "`Int`"} {what} has no bound: give \
          its interval in `mc_hammer bounds [(\"{path}\", lo, hi)]`"
    unless lo ≤ hi do throwError "mc_hammer bounds: the interval of `{path}` is empty"
    if nat && lo < 0 then throwError "mc_hammer bounds: the interval of the `Nat` `{path}` is \
      negative"
    let w := numWidth nat lo hi
    let (inst, toNum) ← if nat then do
        let fits ← mkDecideProof (← mkAppM ``LT.lt #[toExpr hi.toNat, toExpr (2 ^ w)])
        pure (mkApp4 (mkConst ``Packable.nat) (mkNatLit w) (toExpr lo.toNat) (toExpr hi.toNat) fits,
          ``BitVec.toNat)
      else do
        let pow ← mkAppOptM ``Nat.cast #[mkConst ``Int, none, toExpr (2 ^ w)]
        let fits ← mkDecideProof (← mkAppM ``And #[
          ← mkAppM ``LE.le #[← mkAppM ``Neg.neg #[pow], ← mkAppM ``HMul.hMul #[toExpr (2 : Int),
            toExpr lo]],
          ← mkAppM ``LT.lt #[← mkAppM ``HMul.hMul #[toExpr (2 : Int), toExpr hi], pow]])
        pure (mkApp4 (mkConst ``Packable.int) (mkNatLit w) (toExpr lo) (toExpr hi) fits,
          ``BitVec.toInt)
    return ← leaf { width := w, inst, ints := #[path]
                    unpacked := fun v => mkApp2 (mkConst toNum) (mkNatLit w) v }
  if let some n ← bitVecWidth? ty then
    return { width := n, inst := mkApp (mkConst ``Packable.bitVec) (mkNatLit n) }
  if ty.isConstOf ``Bool then
    return ← leaf {
      width := 1
      inst := mkConst ``Packable.bool
      unpacked := fun v => mkApp3 (mkConst ``BitVec.getLsbD) (mkNatLit 1) v (mkNatLit 0) }
  if ty.isConstOf ``Unit || ty.isConstOf ``PUnit then
    return ← leaf {
      width := 0
      inst := mkConst ``Packable.unit
      unpacked := fun _ => mkConst ``Unit.unit }
  let sub (field : String) := if path.isEmpty then field else s!"{path}.{field}"
  if let .app (.app (.const ``Prod _) α) β := ty then
    return prodPacking α β (← packingOf bounds (sub "fst") α) (← packingOf bounds (sub "snd") β)
  let env ← getEnv
  let some name := ty.getAppFn.constName? | fail ty
  unless isStructure env name do fail ty
  let fields := getStructureFields env name
  -- the field types, from a local of the structure type
  let fieldTys ← withLocalDeclD `s ty fun s => fields.mapM fun f => do
    inferType (← mkProjection s f)
  let packs ← (fields.zip fieldTys).mapM fun (f, t) => packingOf bounds (sub f.toString) t
  let (β, pβ) := nestPairs (fieldTys.zip packs).toList
  let toPairs ← withLocalDeclD `s ty fun s => do
    let projs ← fields.mapM fun f => mkProjection s f
    mkLambdaFVars #[s] (← mkNestedPair projs.toList)
  let ctor := getStructureCtor env name
  let mk := mkAppN (mkConst ctor.name (ty.getAppFn.constLevels!)) ty.getAppArgs
  let from_ ← withLocalDeclD `p β fun p => do
    let args ← nestedComponents fields.size p
    mkLambdaFVars #[p] (mkAppN mk args.toArray)
  let h ← withLocalDeclD `s ty fun s => do mkLambdaFVars #[s] (← mkEqRefl s)
  -- built directly: `mkAppM` would check `h` by unfolding the projections of the pairs, each
  -- once per field before it (the kernel checks it in linear time)
  let inst := mkAppN (mkConst ``Packable.ofRetract) #[ty, β, pβ.inst, toPairs, from_, h]
  return { width := pβ.width
           inst
           structs := pβ.structs.push name
           unpacked := fun v => mkAppN mk (unpackedComponents fields.size (pβ.unpacked v)).toArray
           packed := fun x => pβ.packed (toPairs.beta #[x])
           validOf := fun x => pβ.validOf (toPairs.beta #[x])
           ints := pβ.ints }
where
  fail {α : Type} (ty : Expr) : MetaM α :=
    throwError "mc_hammer: the type {ty} is not bit-representable (BitVec, Bool, Unit, Int with \
      bounds, products and structures of these)"

/-- `addDecl` with asynchronous elaboration off: the kernel checks here and now, so a failed
reflection is an error at this point and never an axiom standing in for the declaration. -/
private def addDeclSync (d : Declaration) : MetaM Unit :=
  withOptions (fun o => Elab.async.set o false) (addDecl d)

/-- Add `value : type` as an auxiliary definition, kernel-checked now, and compiled when `compile`
(for native checks). -/
private def addAuxDef (suffix : Name) (type value : Expr)
    (compile : Bool := false) : MetaM Expr := do
  let name ← mkAuxDeclName suffix
  let decl := Declaration.defnDecl
    { name, levelParams := [], type, value, hints := .abbrev, safety := .safe }
  addDeclSync decl
  -- The compiler recurses along the term, as deep as the conjunctions of the property and bounds.
  if compile then
    withOptions (maxRecDepth.set · 65536) (compileDecl decl)
  -- `simp`'s unfolding realises the definition's equation lemma, which an auxiliary declaration
  -- made from a tactic must allow explicitly.
  enableRealizationsForConst name
  return mkConst name

/-- The packing of a type whose values have the path `root`, with the integers in `bounds`, as an
auxiliary definition `_mc_hammer_packable`. -/
def packingDef (bounds : List (String × Int × Int)) (root : String) (ty : Expr) :
    MetaM Packing := do
  let p ← packingOf bounds root ty
  let inst ← addAuxDef `_mc_hammer_packable (mkApp (mkConst ``Packable) ty) p.inst
  return { p with inst, value := p.inst }

/-- `Packable.pack inst x : BitVec inst.width`. -/
private def packE (ty inst x : Expr) : Expr := mkApp3 (mkConst ``Packable.pack) ty inst x
/-- `Packable.unpack inst v`. -/
private def unpackE (ty inst v : Expr) : Expr :=
  mkApp3 (mkConst ``Packable.unpack) ty inst v

/-! ## Normalization -/

/-- Simp's step budget: a transition function with many fields unfolds to a large tree. -/
private def maxSteps : Nat := 10000000

/-- The unfold set: the user's definitions, the packing, and what `bv_normalize` expects
eliminated. The names go in as constants to delta-unfold, not through `addDeclToUnfold`, which
would first generate and check an equation lemma for each (a few milliseconds per design):
`dsimp` unfolds a definition in the set by its value, which is all the reflection needs. -/
private def unfoldTheorems (defs : Array Name) : MetaM SimpTheorems := do
  let mut thms : SimpTheorems := {}
  let fixed : Array Name := #[``BitVec.extractLsb, ``Packable.pack, ``Packable.unpack,
    ``Packable.width, ``Packable.valid, ``Packable.bitVec, ``Packable.bool, ``Packable.unit,
    ``Packable.int, ``Packable.nat, ``Packable.prod, ``Packable.ofRetract]
  for n in defs ++ fixed do
    if (← getEnv).contains n then thms := thms.addDeclToUnfoldCore n
  return thms

/-- `f (ite c t e) = ite c (f t) (f e)` or `f (cond c t e) = cond c (f t) (f e)` for a structure
projection `f` in `projFns`, the rewrite `bv_decide`'s `structuresPass` installs for the structures
it meets. `Normalize.applyIteSimproc` elaborates both sides with `mkAppOptM`, which unifies the
branches against the `Decidable` instance of the condition, large in a transition function; this
builds them directly. -/
private def applyProjSimproc (projFns : Std.HashSet Name) :
    Sym.Simp.Simproc := fun e => e.withApp fun fn args => do
  let .const head _ := fn | return .rfl
  unless projFns.contains head do return .rfl
  let some last := args.back? | return .rfl
  let fnApp := mkAppN fn args.pop
  let (α, β) ← match ← Sym.inferType fnApp with
    | .forallE _ α β _ => if β.hasLooseBVars then return .rfl else pure (α, β)
    | _ => return .rfl
  let u ← Sym.getLevel α
  let v ← Sym.getLevel β
  match_expr last with
  | ite _ c inst t e =>
    let e' ← Sym.share <| mkApp5 (mkConst ``ite [v]) β c inst (mkApp fnApp t) (mkApp fnApp e)
    return .step e' (mkApp7 (mkConst ``apply_ite [u, v]) α β fnApp c inst t e)
  | cond _ c t e =>
    let e' ← Sym.share <| mkApp4 (mkConst ``cond [v]) β c (mkApp fnApp t) (mkApp fnApp e)
    return .step e' (mkApp6 (mkConst ``Bool.apply_cond [u, v]) α β fnApp c t e)
  | _ => return .rfl

/-- Whether the proposition `c` compares numbers, under `¬`, `∧`, `∨`. -/
private partial def comparesNums (c : Expr) : Bool :=
  match_expr c with
  | Not p => comparesNums p
  | And p q => comparesNums p || comparesNums q
  | Or p q => comparesNums p || comparesNums q
  | LT.lt α _ _ _ => (numType? α).isSome
  | LE.le α _ _ _ => (numType? α).isSome
  | GT.gt α _ _ _ => (numType? α).isSome
  | GE.ge α _ _ _ => (numType? α).isSome
  | Eq α _ _ => (numType? α).isSome
  | _ => false

/-- `ite c t e = cond (decide c) t e` at `Int` or on a comparison of integers, conditionals that
`bv_normalize` leaves alone. -/
private def iteToCondSimproc : Sym.Simp.Simproc := fun e => do
  let_expr ite α c inst t f := e | return .rfl
  unless (numType? α).isSome || comparesNums c do return .rfl
  let e' ← Sym.share <| mkApp4 (mkConst ``cond [1]) α (mkApp2 (mkConst ``Decidable.decide) c inst)
    t f
  return .step e' (mkApp4 (mkConst ``Eq.symm [1]) α e' e
    (mkApp5 (mkConst ``Bool.cond_decide [1]) α c inst t f))

/-- `decide` of `∧`, `∨`, `¬` as `&&`, `||`, `!` of `decide`s, which `bv_normalize` leaves alone on
`Int` comparisons. -/
private def decideSimproc : Sym.Simp.Simproc := fun e => do
  let_expr Decidable.decide _ inst := e | return .rfl
  let dec (q d : Expr) := mkApp2 (mkConst ``Decidable.decide) q d
  let (e', h) ← match_expr inst with
    | instDecidableAnd a b da db => pure (mkApp2 (mkConst ``and) (dec a da) (dec b db),
        mkApp5 (mkConst ``Bool.decide_and) a b inst da db)
    | instDecidableOr a b da db => pure (mkApp2 (mkConst ``or) (dec a da) (dec b db),
        mkApp5 (mkConst ``Bool.decide_or) a b inst da db)
    | instDecidableNot a da => pure (mkApp (mkConst ``not) (dec a da),
        mkApp3 (mkConst ``decide_not) a da inst)
    | _ => return .rfl
  return .step (← Sym.share e') h

/-- The projection functions of the structures, which `applyProjSimproc` pushes into `ite` and
`cond`, as `bv_decide`'s `structuresPass` does for the structures it meets. -/
private def projFnsOf (structs : Array Name) : MetaM (Std.HashSet Name) := do
  let env ← getEnv
  let mut projFns : Std.HashSet Name := {}
  for const in structs do
    let info := getStructureInfo env const
    for proj in [:info.fieldNames.size] do
      if let some projFn := info.getProjFn? proj then projFns := projFns.insert projFn
  return projFns

/-- The simp configurations of a reflection, built once. -/
structure Normalizer where
  unfold : Simp.Context
  /-- The `bv_normalize` simp set. -/
  bvThms : Sym.Simp.Theorems
  /-- The projections that `applyProjSimproc` pushes into control flow. -/
  projFns : Std.HashSet Name

/-- The unfold pass, and `bv_normalize`'s rewrite pass (`rewriteRulesPass`) with the projections
of the structures involved pushed into control flow. -/
private def Normalizer.mk' (thms : SimpTheorems) (structs : Array Name) :
    MetaM Normalizer := do
  let unfold ← Simp.mkContext
    -- `instances`: the built `valid` has the unfolded value in its `Decidable` instances too
    (config := { zeta := true, zetaDelta := true, proj := true, failIfUnchanged := false
                 maxSteps := maxSteps, instances := true })
    (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
  return { unfold, bvThms := ← bvNormalizeExt.getTheorems, projFns := ← projFnsOf structs }

/-- Unfold by `dsimp`: definitional, so no proof. -/
private def Normalizer.dsimpUnfold (N : Normalizer) (e : Expr) : MetaM Expr := do
  return (← Lean.Meta.dsimp e N.unfold).1

/-- Both stages. Returns the normal form and the proof, `none` when every step was definitional.
The second runs `rewriteRulesPass`'s definitional and rewriting simplifiers on the maximally
shared term, which `Sym` requires, with `applyProjSimproc` and the reduction of projections of
constructors added. -/
def Normalizer.run (N : Normalizer) (e : Expr) : MetaM (Expr × Option Expr) := do
  let e ← N.dsimpUnfold e
  let cache : ST.Ref IO.RealWorld Lean.Meta.Tactic.BVDecide.Normalize.OpCache ← ST.mkRef {}
  Sym.SymM.run do
    let e ← Sym.shareCommon e
    let e ← Sym.dsimp e
      { pre := Sym.DSimp.evalGround >> Sym.DSimp.zeta >> Sym.DSimp.zetaDeltaAll
          >> Sym.DSimp.beta >> Lean.Meta.Tactic.BVDecide.Normalize.rewriteDsimproc }
      { maxSteps, instances := true }
    let discharger := Sym.Simp.mkDischargerFromSimproc Sym.Simp.evalGround
    let methods : Sym.Simp.Methods :=
      { -- `done` is dropped, to rewrite in the arms of an `ite` whose condition does not resolve
        pre := (fun e => do
            match ← Sym.Simp.simpControl e with
            | .rfl _ cd => return .rfl false cd
            | .step e' h _ cd => return .step e' h false cd)
          >> applyProjSimproc N.projFns
        post := Sym.Simp.evalGround >> Sym.Simp.reduceProj >> iteToCondSimproc >> decideSimproc >>
          Lean.Meta.Tactic.BVDecide.Normalize.rewriteSimproc cache
          >> N.bvThms.rewrite (d := discharger) }
    match ← Sym.simp e methods { maxSteps } with
    | .rfl .. => return (e, none)
    | .step e' h .. => return (e', some h)

/-- The definitions of `e` from outside Lean's own libraries: those that the user may have meant to
unfold. -/
private def definitionsIn (e : Expr) : MetaM (List Name) := do
  let env ← getEnv
  let lean := [`Init, `Std, `Lean]
  return e.getUsedConstants.toList.filter fun c =>
    match env.find? c with
    | some (.defnInfo _) => !(isAuxRecursor env c || isNoConfusion env c) &&
        match env.getModuleIdxFor? c with
        | some idx => !lean.contains (env.header.moduleNames[idx.toNat]!.getRoot)
        | none => true
    | _ => false

/-! ## Reification into quoted terms -/

/-- The two atoms and the widths, as expressions. -/
structure Atoms where
  nS : Expr
  nI : Expr
  state : FVarId
  input : FVarId

/-- Reification, memoized on the normal form's subterms, which `Sym` shares maximally. -/
private abbrev ReifyM := StateRefT (Std.HashMap Expr Expr) MetaM

/-- The quoted `Term` of a normal form over the two atoms. Fails on anything else: nothing is
atomised, so a construct `bv_normalize` leaves that `Term` lacks is an error, not a free input. -/
private partial def reify (A : Atoms) (e : Expr) : ReifyM Expr := do
  if let some r := (← get).get? e then return r
  let r ← go e
  -- a node other than a leaf is shared, its id the number of nodes before it
  let leaf := [``Term.state, ``Term.input, ``Term.const, ``Term.bconst, ``Term.nconst,
    ``Term.iconst].contains r.getAppFn.constName!
  let r ← if leaf then pure r
    else pure (term ``Term.share #[← kindOf (← inferType e), mkNatLit (← get).size, r])
  modify (·.insert e r)
  return r
where
  rec' (x : Expr) : ReifyM Expr := reify A x
  /-- The constructor `c` of `Term A.nS A.nI` applied to `args`. -/
  term (c : Name) (args : Array Expr) : Expr := mkAppN (mkConst c) (#[A.nS, A.nI] ++ args)
  kindOf (α : Expr) : ReifyM Expr := do
    if α.isConstOf ``Bool then return mkConst ``Kind.bool
    if let some nat := numType? α then return mkApp (mkConst ``Kind.num) (toExpr nat)
    let some w ← bitVecWidth? α | throwError "mc_hammer: a `cond` at type {α}"
    return tyBvE w
  bvW (x : Expr) : ReifyM Nat := do
    let some w ← bitVecWidth? (← inferType x)
      | throwError "mc_hammer: no literal width for {x} : {← inferType x}"
    return w
  lit (n : Expr) (msg : String) : ReifyM Expr := do
    let some n ← getNatValue? n | throwError "mc_hammer: {msg}"
    return mkNatLit n
  const (w : Nat) (v : Expr) : Expr := term ``Term.const #[mkNatLit w, v]
  -- `Eq.refl w`, the proof that a result's width is `w`
  widthRfl (w : Nat) : Expr := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) (mkNatLit w)
  bin (a : Expr) (op : Name) (b : Expr) : ReifyM Expr := do
    return term ``Term.bin #[mkNatLit (← bvW a), ← rec' a, mkConst op, ← rec' b]
  un (op : Expr) (a : Expr) : ReifyM Expr := do
    return term ``Term.un #[mkNatLit (← bvW a), op, ← rec' a]
  rotate (op : Name) (a n : Expr) : ReifyM Expr := do
    un (mkApp (mkConst op) (← lit n "a rotation by a non-literal amount")) a
  shift (c : Name) (a b : Expr) : ReifyM Expr := do
    return term c #[mkNatLit (← bvW a), mkNatLit (← bvW b), ← rec' a, ← rec' b]
  gate (g : Name) (a b : Expr) : ReifyM Expr := do
    return term ``Term.gate #[mkConst g, ← rec' a, ← rec' b]
  ibin (nat : Bool) (a : Expr) (op : Name) (b : Expr) : ReifyM Expr := do
    return term ``Term.ibin #[toExpr nat, ← rec' a, mkConst op, ← rec' b]
  icmp (nat : Bool) (op : Name) (a b : Expr) : ReifyM Expr := do
    return term ``Term.icmp #[toExpr nat, mkConst op, ← rec' a, ← rec' b]
  /-- A number, an `Int` or (`nat`) a `Nat`: a closed term is a literal. -/
  goNum (nat : Bool) (e : Expr) : ReifyM Expr := do
    if !e.hasFVar then return term (if nat then ``Term.nconst else ``Term.iconst) #[e]
    match_expr e with
    | HAdd.hAdd _ _ _ _ a b => ibin nat a ``IntOp.add b
    | HSub.hSub _ _ _ _ a b => ibin nat a ``IntOp.sub b
    | HMul.hMul _ _ _ _ a b => ibin nat a ``IntOp.mul b
    | HDiv.hDiv _ _ _ _ a b => ibin nat a ``IntOp.div b
    | HMod.hMod _ _ _ _ a b => ibin nat a ``IntOp.mod b
    | Min.min _ _ a b => ibin nat a ``IntOp.min b
    | Max.max _ _ a b => ibin nat a ``IntOp.max b
    | Neg.neg _ _ a => return term ``Term.ineg #[← rec' a]
    | BitVec.toInt w x => return term ``Term.toInt #[w, ← rec' x]
    | BitVec.toNat w x => return term ``Term.toNat #[w, ← rec' x]
    | NatCast.natCast _ _ n => return term ``Term.cast #[← rec' n]
    | cond α c t f => return term ``Term.ite #[← kindOf α, ← rec' c, ← rec' t, ← rec' f]
    | _ => throwError "mc_hammer: the reifier does not support the number `{e}` in the normal \
        form (numbers: literals, `+ - * / %`, `min`, `max`, negation, `if`, `Nat` as `Int`, and \
        `toInt` and `toNat` of a word)"
  go (e : Expr) : ReifyM Expr := do
    if let some nat := numType? (← inferType e) then return ← goNum nat e
    if let .fvar id := e then
      if id == A.state then return term ``Term.state #[]
      if id == A.input then return term ``Term.input #[]
      if let some (.ldecl _ _ _ _ v _ _) := (← getLCtx).find? id then return ← rec' v
      throwError "mc_hammer: the normal form reads the variable {e}"
    if e.isLet then
      -- a `let` the normal form kept: the variable stands for its value
      return ← lambdaLetTelescope e fun _ b => rec' b
    match_expr e with
    | OfNat.ofNat α _ _ =>
      let some w ← bitVecWidth? α | throwError "mc_hammer: a numeral at type {α}"
      return const w e
    | BitVec.ofNat w x =>
      let some w ← getNatValue? w | throwError "mc_hammer: `BitVec.ofNat` at a non-literal width"
      if x.hasFVar then return term ``Term.ofNat #[mkNatLit w, ← rec' x]
      return const w e
    | BitVec.ofBool b =>
      return term ``Term.ite #[tyBvE 1, ← rec' b, const 1 (toExpr (1#1)), const 1 (toExpr (0#1))]
    | HAnd.hAnd _ _ _ _ a b => bin a ``BVBinOp.and b
    | HOr.hOr _ _ _ _ a b => bin a ``BVBinOp.or b
    | HXor.hXor _ _ _ _ a b => bin a ``BVBinOp.xor b
    | HAdd.hAdd _ _ _ _ a b => bin a ``BVBinOp.add b
    | HMul.hMul _ _ _ _ a b => bin a ``BVBinOp.mul b
    | HDiv.hDiv _ _ _ _ a b => bin a ``BVBinOp.udiv b
    | HMod.hMod _ _ _ _ a b => bin a ``BVBinOp.umod b
    | Complement.complement _ _ a => un (mkConst ``UnOp.not) a
    | BitVec.rotateLeft _ a n => rotate ``UnOp.rotateLeft a n
    | BitVec.rotateRight _ a n => rotate ``UnOp.rotateRight a n
    | HAppend.hAppend _ _ _ _ a b =>
      let w ← bvW e
      return term ``Term.append
        #[mkNatLit (← bvW a), mkNatLit (← bvW b), mkNatLit w, ← rec' a, ← rec' b, widthRfl w]
    | BitVec.extractLsb' _ start len x =>
      return term ``Term.extract #[mkNatLit (← bvW x),
        ← lit start "`extractLsb'` at a non-literal start",
        ← lit len "`extractLsb'` at a non-literal length", ← rec' x]
    | BitVec.replicate _ n x =>
      let w ← bvW e
      return term ``Term.replicate
        #[mkNatLit (← bvW x), mkNatLit w, ← lit n "`replicate` at a non-literal count", ← rec' x,
          widthRfl w]
    | HShiftLeft.hShiftLeft _ β _ _ a b =>
      let_expr BitVec _ := β | throwError "mc_hammer: a shift by a `Nat` survived normalisation"
      shift ``Term.shiftLeft a b
    | HShiftRight.hShiftRight _ β _ _ a b =>
      let_expr BitVec _ := β | throwError "mc_hammer: a shift by a `Nat` survived normalisation"
      shift ``Term.shiftRight a b
    | BitVec.sshiftRight' _ _ a b => shift ``Term.arithShiftRight a b
    | cond α c t f => return term ``Term.ite #[← kindOf α, ← rec' c, ← rec' t, ← rec' f]
    | BitVec.ofInt w x => return term ``Term.ofInt #[w, ← rec' x]
    | Decidable.decide p _ =>
      match_expr p with
      | LT.lt α _ a b => num e α fun nat => icmp nat ``CmpOp.lt a b
      | LE.le α _ a b => num e α fun nat => icmp nat ``CmpOp.le a b
      | GT.gt α _ a b => num e α fun nat => icmp nat ``CmpOp.lt b a
      | GE.ge α _ a b => num e α fun nat => icmp nat ``CmpOp.le b a
      | Eq α a b => num e α fun nat => icmp nat ``CmpOp.eq a b
      | _ => unsupported e
    | BEq.beq α _ a b =>
      if α.isConstOf ``Bool then gate ``Gate.beq a b
      else return term ``Term.eq #[mkNatLit (← bvW a), ← rec' a, ← rec' b]
    | BitVec.ult _ a b => return term ``Term.ult #[mkNatLit (← bvW a), ← rec' a, ← rec' b]
    | BitVec.getLsbD _ x k =>
      return term ``Term.getLsbD
        #[mkNatLit (← bvW x), ← rec' x, ← lit k "`getLsbD` at a non-literal index"]
    | and a b => gate ``Gate.and a b
    | or a b => gate ``Gate.or a b
    | xor a b => gate ``Gate.xor a b
    | bne _ _ a b => return term ``Term.not #[← gate ``Gate.beq a b]
    | not a => return term ``Term.not #[← rec' a]
    | Bool.true => return term ``Term.bconst #[mkConst ``Bool.true]
    | Bool.false => return term ``Term.bconst #[mkConst ``Bool.false]
    | _ => unsupported e
  /-- `k` at `Nat` or `Int`; at another type, the comparison `e` is unsupported. -/
  num (e α : Expr) (k : Bool → ReifyM Expr) : ReifyM Expr := do
    let some nat := numType? α | unsupported e
    k nat
  unsupported {α : Type} (e : Expr) : ReifyM α := do
    let unfolded ← definitionsIn e
    let hint := if unfolded.isEmpty then m!"the machine's definitions may use an operation the \
        reflection lacks" else m!"it reads the definitions {unfolded}, which `mc_hammer [...]` \
        unfolds when named"
    throwError "mc_hammer: the reifier does not support the node `{e.getAppFn}` in the normal \
      form; {hint}"

/-! ## The reflected machine -/

/-- What the tactic learns about a goal's machine: the packings, whose widths are the machine's,
the auxiliary netlist constant, the four lemmas `alwaysUnder_of_obeys` consumes, and one per atom
of an LTL property. -/
structure Reflected where
  σ : Expr
  ι : Expr
  packS : Packing
  packI : Packing
  netlistE : Expr
  thmInit : Expr
  thmNext : Expr
  thmBad : Expr
  thmConstr : Expr
  thmAtoms : Array Expr
  /-- The packing of the state with the intervals of `within`, if given. -/
  packW? : Option Packing
  /-- `W : σ → Prop`, the box of `within`: `fun s => valid s = true` in `packW?`, or `True`. -/
  W : Expr

/-- `decide p`, its instance built along `¬`, `∧`, `∨`, `↔` and searched for only at the other
propositions: instance search gives up on large conjunctions. -/
partial def mkDecideOf (p : Expr) : MetaM Expr :=
  return mkApp2 (mkConst ``Decidable.decide) p (← inst p)
where
  inst (p : Expr) : MetaM Expr := do
    let bin (n : Name) a b := do return mkApp4 (mkConst n) a b (← inst a) (← inst b)
    match_expr p with
    | Not a => return mkApp2 (mkConst ``instDecidableNot) a (← inst a)
    | And a b => bin ``instDecidableAnd a b
    | Or a b => bin ``instDecidableOr a b
    | Iff a b => bin ``instDecidableIff a b
    | _ => synthInstance (mkApp (mkConst ``Decidable) p)

/-- Add the auxiliary theorem `value : type`, kernel-checked now. -/
def mkThm (suffix : Name) (type value : Expr) : MetaM Expr := do
  let name ← mkAuxDeclName suffix
  addDeclSync (.thmDecl { name, levelParams := [], type, value })
  return mkConst name

/-- `a = b` at `ty`. -/
private def eqE (ty a b : Expr) : Expr := mkApp3 (mkConst ``Eq [1]) ty a b

/-- `lhs = rhs` from `lhs ≡ nf` (by `Eq.refl`) and the simp proof `rhs = nf`, if any. -/
private def reflThenSimp (ty lhs rhs nf : Expr) (proof? : Option Expr) : Expr :=
  match proof? with
  | none => mkApp2 (mkConst ``Eq.refl [1]) ty lhs
  | some h =>
    mkApp6 (mkConst ``Eq.trans [1]) ty lhs nf rhs (mkApp2 (mkConst ``Eq.refl [1]) ty lhs)
      (mkApp4 (mkConst ``Eq.symm [1]) ty rhs nf h)

/-- From `h : b = decide p` (where `p ≡ q` definitionally), the iff `b = true ↔ q`. -/
private def iffOfDecideEq (b d q h : Expr) : MetaM Expr := do
  let_expr Decidable.decide p inst := d | throwError "mc_hammer: expected `decide`, found {d}"
  let iff := mkApp2 (mkConst ``decide_eq_true_iff) p inst
  let motive := Expr.lam `x (mkConst ``Bool)
    (mkApp2 (mkConst ``Iff) (eqE (mkConst ``Bool) (.bvar 0) (mkConst ``Bool.true)) q) .default
  let congr := mkApp6 (mkConst ``congrArg [1, 1]) (mkConst ``Bool) (mkSort .zero) b d motive h
  return mkApp4 (mkConst ``Eq.mpr [0]) (mkApp motive b).headBeta (mkApp motive d).headBeta congr iff

/-- `e` with `defs`, the packings `packings`, and `Packable.valid` unfolded by `dsimp`, as the
obligations about the bounds of inputs are stated to `omega` and `grind`. -/
def unfoldValid (defs : Array Name) (packings : Array Packing) (e : Expr) : MetaM Expr := do
  let thms ← unfoldTheorems (defs ++ packings.map (·.inst.constName!))
  let ctx ← Simp.mkContext (config := { zeta := true, proj := true, failIfUnchanged := false })
    (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
  return (← Lean.Meta.dsimp e ctx).1

/-- The `init` and `next` of `Machine.mk init next`, which the machine `m` unfolds to in at most 32
steps. -/
def machineArgs (m : Expr) : MetaM (Expr × Expr) :=
  go m 32
where
  go (e : Expr) (fuel : Nat) : MetaM (Expr × Expr) := do
    let e ← whnfCore e
    if e.isAppOfArity ``MCHammer.Machine.mk 4 then
      return (e.getArg! 2, e.getArg! 3)
    match fuel, ← unfoldDefinition? e with
    | fuel + 1, some e => go e fuel
    | _, _ => throwError "mc_hammer: the machine {m} does not unfold to `Machine.mk init next`"

/-- Reflect `Machine.mk init next : Machine σ ι` with the guarantee `G : σ → ι → Prop`, the
assumption `A : σ → ι → Prop`, and the atoms `atoms : σ → ι → Prop` of an LTL property, unfolding
`defs`, with the numbers of the state and the input in the intervals `bounds`, and those of the
state that `within` names also in its intervals. -/
def reflectMachine (defs : Array Name) (bounds within : List (String × Int × Int))
    (σ ι init next G A : Expr) (atoms : Array Expr) : MetaM Reflected := do
  -- 1. packings
  let packS ← packingDef bounds "" σ
  let packI ← packingDef bounds "input" ι
  for (x, _) in bounds do
    unless packS.ints.contains x || packI.ints.contains x do
      throwError "mc_hammer bounds: `{x}` is not an `Int` or `Nat` of the state or the input"
  for (x, _) in within do
    unless packS.ints.contains x do
      throwError "mc_hammer bounds … within: `{x}` is not an `Int` or `Nat` of the state"
  let packW? ← if within.isEmpty then pure none else some <$> packingDef (within ++ bounds) "" σ
  let W := match packW? with
    | some packW => .lam `s σ (eqE (mkConst ``Bool)
        (mkApp3 (mkConst ``Packable.valid) σ packW.inst (.bvar 0)) (mkConst ``Bool.true)) .default
    | none => .lam `s σ (mkConst ``True) .default
  let nS := packS.width
  let nI := packI.width
  let structs := (packS.structs ++ packI.structs).toList.eraseDups.toArray.push ``Prod
  let norm ← Normalizer.mk' (← unfoldTheorems defs) structs
  withLocalDeclD `s' (bitVecE nS) fun s' => withLocalDeclD `i' (bitVecE nI) fun i' => do
    let us := unpackE σ packS.inst s'
    let ui := unpackE ι packI.inst i'
    -- The unpacked state and input, unfolded: the lemmas are stated with `unpack`, the normal
    -- forms are computed from the unfolded values, and the two are definitionally equal.
    let us' := packS.unpacked s'
    let ui' := packI.unpacked i'
    -- 2. the three bodies and their normal forms
    let bodyN := packE σ packS.inst (mkApp2 next us ui)
    -- The bad bit also guards the bounds of the next state's numbers and the box `W`: stated with
    -- `valid` and `W`, normalized from their unfolded forms.
    let propBOf (valid : Expr → Expr) (W : Expr → Expr) (s i : Expr) :=
      mkApp (mkConst ``Not) (mkAnd (mkApp2 G s i).headBeta (mkAnd
        (eqE (mkConst ``Bool) (valid (mkApp2 next s i)) (mkConst ``Bool.true))
        (W (mkApp2 next s i))))
    let propB := propBOf (mkApp3 (mkConst ``Packable.valid) σ packS.inst) (mkApp W · |>.headBeta)
    let propB' := propBOf packS.validOf fun x => match packW? with
      | some packW => eqE (mkConst ``Bool) (packW.validOf x) (mkConst ``Bool.true)
      | none => mkConst ``True
    let propC (s i : Expr) := (mkApp2 A s i).headBeta
    -- `decide (prop s i)` and its normal form with the proof
    let normBit (prop : Expr → Expr → Expr) : MetaM (Expr × Expr × Option Expr) := do
      let dec ← mkDecideOf (← norm.dsimpUnfold (prop us' ui'))
      return (dec, ← norm.run dec)
    let bitB ← normBit propB'
    let bitC ← normBit propC
    let bitsA ← atoms.mapM fun p => normBit fun s i => (mkApp2 p s i).headBeta
    let (nfN, hN) ← norm.run (packS.packed (mkApp2 next us' ui'))
    -- 3. reify
    let leaves : Atoms := ⟨mkNatLit nS, mkNatLit nI, s'.fvarId!, i'.fvarId!⟩
    let ((tN, tB, tC, tA), _) ← (do pure (← reify leaves nfN, ← reify leaves bitB.2.1,
      ← reify leaves bitC.2.1, ← bitsA.mapM fun (b : Expr × Expr × Option Expr) =>
        reify leaves b.2.1)).run {}
    -- 4. the reset, a constant: the kernel's evaluator computes its value (no compiled code of
    --    the design is needed) and re-checks it by `decide` below
    let packedInit := packE σ packS.inst init
    let initVal : BitVec nS ← do
      let toNat := mkApp2 (mkConst ``BitVec.toNat) (mkNatLit nS) packedInit
      match Kernel.whnf (← getEnv) (← getLCtx) toNat with
      | .ok (.lit (.natVal n)) => pure (BitVec.ofNat nS n)
      | .ok e => throwError "mc_hammer: the reset `{init}` does not evaluate to a constant; its \
          value reduced to {e}"
      | .error error => throwError "mc_hammer: the reset `{init}` does not evaluate: \
          {error.toMessageData (← getOptions)}"
    let netlistTy := mkApp2 (mkConst ``Netlist) (mkNatLit nS) (mkNatLit nI)
    let boolTerm := mkApp3 (mkConst ``Term) (mkNatLit nS) (mkNatLit nI) (mkConst ``Kind.bool)
    let netlistVal :=
      mkAppN (mkConst ``Netlist.mk) #[mkNatLit nS, mkNatLit nI, toExpr initVal, tN, tB, tC,
        ← mkListLit boolTerm tA.toList]
    -- Native checks need compiled code, avoiding compiler unfolding of the entire term.
    let netlistE ← addAuxDef `_mc_hammer_netlist netlistTy netlistVal (compile := true)
    -- 5. the lemmas
    let initE := mkApp3 (mkConst ``Netlist.init) (mkNatLit nS) (mkNatLit nI) netlistE
    let initProp := eqE (bitVecE nS) packedInit initE
    let initInst := mkApp3 (mkConst ``instDecidableEqBitVec) (mkNatLit nS) packedInit initE
    let thmInit ← mkThm `_mc_hammer_init initProp <|
      mkApp3 (mkConst ``of_decide_eq_true) initProp initInst
        (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true))
    let field (name : Name) := mkApp3 (mkConst name) (mkNatLit nS) (mkNatLit nI) netlistE
    let evalOf (ty term : Expr) : Expr :=
      mkAppN (mkConst ``Term.eval) #[mkNatLit nS, mkNatLit nI, ty, s', i', term]
    let evalN := evalOf (tyBvE nS) (field ``Netlist.next)
    let thmNext ← mkThm `_mc_hammer_next
      (← mkForallFVars #[s', i'] (eqE (bitVecE nS) evalN bodyN))
      (← mkLambdaFVars #[s', i'] (reflThenSimp (bitVecE nS) evalN bodyN nfN hN))
    -- `∀ s' i', eval field = true ↔ prop (unpack s') (unpack i')`
    let bitThm (suffix : Name) (term : Expr) (prop : Expr → Expr → Expr)
        (bit : Expr × Expr × Option Expr) : MetaM Expr := do
      let (dec, nf, h) := bit
      let eval := evalOf (mkConst ``Kind.bool) term
      let p := prop us ui
      mkThm suffix (← mkForallFVars #[s', i'] (mkApp2 (mkConst ``Iff)
          (eqE (mkConst ``Bool) eval (mkConst ``Bool.true)) p))
        (← mkLambdaFVars #[s', i'] (← iffOfDecideEq eval dec p
          (reflThenSimp (mkConst ``Bool) eval dec nf h)))
    let thmBad ← bitThm `_mc_hammer_bad (field ``Netlist.bad) propB bitB
    let thmConstr ← bitThm `_mc_hammer_constr (field ``Netlist.constr) propC bitC
    -- Atom `j` is `N.atoms.getD j (.bconst false)`, so that the lemma does not repeat its term.
    let thmAtoms ← (atoms.zip bitsA).zipIdx.mapM fun ((p, bit), j) =>
      bitThm `_mc_hammer_atom (mkApp4 (mkConst ``List.getD [0]) boolTerm (field ``Netlist.atoms)
        (mkNatLit j) (mkApp3 (mkConst ``Term.bconst) (mkNatLit nS) (mkNatLit nI)
          (mkConst ``Bool.false))) (fun s i => (mkApp2 p s i).headBeta) bit
    return { σ, ι, packS, packI, netlistE, thmInit, thmNext, thmBad, thmConstr, thmAtoms,
             packW?, W }
end MCHammer.Machine.Meta
