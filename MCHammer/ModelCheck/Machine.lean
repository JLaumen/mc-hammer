import MCHammer.ModelCheck.Circuit
import MCHammer.ModelCheck.Reify
import MCHammer.Machine.Refute
import MCHammer.Smv.Quote
import MCHammer.Machine.Transfer

/-!
# Goals about Lean machines

`m.Always G`, `m.AlwaysUnder A G`, `m.Satisfies φ`, their negations, `m.Reaches P` (as
`¬ m.Always fun s i => ¬ P s i`), and `m.Violates φ` for a machine `m` that unfolds to
`Machine.mk init next` over bit-representable state and input types (`Machine.Packable`):

1. `Machine.Meta.reflectMachine` reflects the machine, the guarantee, the assumption, and the atoms
   of `φ` into a compiled `Netlist` and its reflection lemmas, unfolding the definitions that
   `mc_hammer [defs]` names and the head constants of `next`, `G`, `A` and the atoms;
2. rIC3 checks the circuit `Netlist.toCircuit N` as a circuit's `IsSafe` goal, or
   `Netlist.toLiveCircuit N ψ` for the tableau `ψ` of `¬ φ` as an `IsLive` goal
   (`ModelCheck/Circuit`), and `G p` for an atom `p` as `m.Always p`;
3. `Netlist.obeys_of_isSafe` and `Machine.alwaysUnder_of_obeys` carry the circuit's safety back to
   `m`, `Machine.always_of_alwaysUnder` for a goal without an assumption, and
   `Machine.satisfies_of_isLive` the live circuit's liveness, with the proof that the netlist's
   atoms reflect those of `φ` (`Ltl.Reflects`).

Both need the states and inputs of every run valid in their packing: for an `Int` or `Nat`
field, inside the interval that `mc_hammer bounds [("path", lo, hi), …]` gives it. The safety
circuit's bad bit also fires on a step that leaves an interval, so rIC3 proves the bounds of the
state with the guarantee; an LTL goal over numbers has the safety circuit checked for this alone.
The assumption of `m.AlwaysUnder A G` must keep the input in its intervals (`omega` or `grind`).
Without numbers, every value is valid. A goal about a composition can follow from a hypothesis
about its machine and a claim about its component (`proveComposed?`).

A counterexample is reported as an error that lists the trace's states and inputs, decoded into
the machine's types when they have a `Repr` instance. For a negated goal it is the proof:
`Machine.violatesB` checks the run on the trace's inputs against the machine, and
`Machine.lassoB` the lasso and the trace's guesses for an LTL property, evaluated by the kernel in
an auxiliary theorem; `Machine.not_alwaysUnder_of_violatesB` and
`Machine.not_satisfies_of_lassoB` give the negation, `Machine.reaches_of_not_always` the run that
reaches `P`.
-/

open Lean
open Lean.Meta

namespace MCHammer

/-- What a goal claims of a machine: `Always G`, `AlwaysUnder A G` (`A? = some A`), or
`Satisfies φ`. -/
inductive MachineClaim where
  | always (A? : Option Expr) (G : Expr)
  | satisfies (φ : Expr)

/-- Whether a goal is negated, and the state and input types, the machine, and the claim of a
goal `m.Always G`, `m.AlwaysUnder A G`, `m.Satisfies φ`, or its negation (`m.Violates φ`
included), after its `let`s, if it is one. -/
def machineGoal? (goal : Expr) : MetaM (Option (Bool × Expr × Expr × Expr × MachineClaim)) := do
  let goal ← zetaReduce (← whnfCore goal)
  let (negated, goal) := match_expr goal with
    | Not p => (true, p.consumeMData)
    | _ => (false, goal)
  match_expr ← whnfCore goal with
  | Machine.Always σ ι m G => return some (negated, σ, ι, m, .always none G)
  | Machine.AlwaysUnder σ ι m A G => return some (negated, σ, ι, m, .always (some A) G)
  | Machine.Satisfies σ ι m φ => return some (negated, σ, ι, m, .satisfies φ)
  | Machine.Violates σ ι m φ => return if negated then none else some (true, σ, ι, m, .satisfies φ)
  | _ => return none

/-- The goal `m.Reaches P` as `¬ m.Always fun s i => ¬ P s i` (`Machine.reaches_of_not_always`),
any other goal unchanged. -/
def reachesGoal (goal : MVarId) : MetaM MVarId := do
  unless (← whnfCore (← zetaReduce (← goal.getType))).isAppOfArity ``Machine.Reaches 4 do
    return goal
  let [goal] ← goal.apply (mkConst ``Machine.reaches_of_not_always)
    | throwError "mc_hammer: `m.Reaches P` is not `¬ m.Always fun s i => ¬ P s i`"
  return goal

/-- The SMV formula `φ.toSmv n` of an LTL formula `φ` whose atoms, unfolded, are pushed from `n`
on. -/
private partial def ltlAtoms (φ : Expr) : StateT (Array Expr) MetaM Smv.Ltl := do
  let node ← whnf φ
  let args := node.getAppArgs
  let sub (k : Nat) := ltlAtoms args[k]!
  match node.getAppFn.constName?, args.size with
  | some ``Machine.Ltl.atom, 3 =>
    modifyGet fun atoms => (.atom (.var atoms.size), atoms.push args[2]!)
  | some ``Machine.Ltl.not, 3 => return .not (← sub 2)
  | some ``Machine.Ltl.next, 3 => return .next (← sub 2)
  | some ``Machine.Ltl.eventually, 3 => return .eventually (← sub 2)
  | some ``Machine.Ltl.always, 3 => return .always (← sub 2)
  | some ``Machine.Ltl.and, 4 => return .and (← sub 2) (← sub 3)
  | some ``Machine.Ltl.or, 4 => return .or (← sub 2) (← sub 3)
  | some ``Machine.Ltl.implies, 4 => return .implies (← sub 2) (← sub 3)
  | some ``Machine.Ltl.iff, 4 => return .iff (← sub 2) (← sub 3)
  | some ``Machine.Ltl.until, 4 => return .until (← sub 2) (← sub 3)
  | some ``Machine.Ltl.release, 4 => return .release (← sub 2) (← sub 3)
  | _, _ => throwError "mc_hammer: the property {φ} does not unfold to a `Machine.Ltl` formula"

/-- The proof of `φ.Reflects b n` from `atom j`, the proof for atom `j`, counting the atoms from `n`
on, for a formula that `ltlAtoms` accepted. -/
private partial def reflectsProof (atom : Nat → Expr) (φ : Expr) : StateT Nat MetaM Expr := do
  let node ← whnf φ
  let args := node.getAppArgs
  if node.isAppOfArity ``Machine.Ltl.atom 3 then
    return atom (← getModify (· + 1))
  else if args.size == 3 then
    reflectsProof atom args[2]!
  else
    let l ← reflectsProof atom args[2]!
    let r ← reflectsProof atom args[3]!
    mkAppM ``And.intro #[l, r]

/-- The value of `ty` whose packing in `packing` has the bits `bits`. -/
private def unpackBitsE (ty : Expr) (packing : Machine.Meta.Packing) (bits : Nat) : Expr :=
  mkApp3 (mkConst ``Machine.Packable.unpack) ty packing.value
    (mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit packing.width) (mkNatLit bits))

/-- A value of `ty`, packed in `packing`, given by its bits: shown with `Repr` when `ty` has an
instance and its unpacking evaluates, as a bit-vector literal otherwise. -/
private def showPacked (ty : Expr) (packing : Machine.Meta.Packing) (bits : Nat) :
    MetaM String := do
  try
    let text := mkApp4 (mkConst ``Std.Format.pretty)
      (← mkAppM ``repr #[unpackBitsE ty packing bits]) (mkNatLit 10000) (mkNatLit 0) (mkNatLit 0)
    unsafe evalExpr String (mkConst ``String) text
  catch _ => return s!"{bits}#{packing.width}"

/-- The number whose `width` bits are those of the variables from `first` on in a replayed row. -/
private def rowWord (row : ByteArray) (first width : Nat) : Nat :=
  (List.range width).foldr (fun j acc =>
    2 * acc + (Aiger.Counterexample.rowValue row (2 * (first + j))).toNat) 0

/-- Explain a counterexample of the circuit of the reflection `r`, whose state bits begin at
variable `first`, that refutes the goal `claim`, listing the trace's cycles. -/
private def machineRefuted (r : Machine.Meta.Reflected) (first : Nat) (circuit : Aiger.Circuit)
    (claim : String) (counterexample : Aiger.Counterexample) : MetaM String := do
  match violation circuit counterexample with
  | .error error => return s!"rIC3 found a counterexample, so {claim} cannot be proved; \
      mc-hammer could not check it: {error}"
  | .ok v =>
    let mut lines := #[]
    for (row, k) in v.rows.toList.zipIdx do
      lines := lines.push s!"  cycle {k}: state \
        {← showPacked r.σ r.packS (rowWord row first r.packS.width)}, \
        input {← showPacked r.ι r.packI (rowWord row 1 r.packI.width)}"
    let how := match v.loop with
      | none => s!"The guarantee fails in the last cycle{if r.packS.ints.isEmpty then "" else
          s!", or the next state leaves the bounds of `mc_hammer bounds`\
            {if r.packW?.isSome then " or its box `within`" else ""}"}, the assumption (if any) \
          holding up to it"
      | some loop => s!"The property fails on the run that, after the last cycle, repeats the \
          cycles from cycle {loop} on forever"
    return s!"rIC3 found a run that violates the property, so {claim} cannot be proved. \
      {how}:\n{"\n".intercalate lines.toList}"

/-- A proof of `¬ (Machine.mk init next).AlwaysUnder A G` (`guarded`), of `¬ … .Always G`, or of
`¬ … .Satisfies φ` (`ltl? = some (φ, φ.toSmv 0)`, with the atoms `atoms`), from rIC3's
counterexample on the circuit `t` of the reflection `r`, whose guesses begin at variable
`nI + 1`: the trace's inputs, unpacked, give a run that `Machine.violatesB` or `Machine.lassoB`
checks against the machine, evaluated by the kernel. Messages call the goal `¬ claim`. -/
private def refuteMachine (r : Machine.Meta.Reflected) (circuit : Aiger.Circuit) (t : Target)
    (claim : String) (init next A G : Expr) (guarded : Bool) (ltl? : Option (Expr × Smv.Ltl))
    (atoms : Array Expr) : MetaM (Expr × Timings) := do
  let (some (v, message), timings) ← findViolation circuit t
    | throwError "rIC3 reports that the property holds, so `¬ {claim}` cannot be proved; use \
        `{claim}` to verify its certificate"
  let started ← IO.monoNanosNow
  let nI := r.packI.width
  let inputs := v.rows.toList.map fun row => unpackBitsE r.ι r.packI (rowWord row 1 nI)
  let i :: is := inputs | throwError "{message}\nthe counterexample has no cycles"
  let is ← mkListLit r.ι is
  let undecidable := m!"mc_hammer: the properties of `¬ {claim}` must be decidable to check a \
    counterexample"
  let (check, proof) ← match ltl? with
    | none => do
      let decides (P : Expr) := withLocalDeclD `s r.σ fun s => withLocalDeclD `i r.ι fun i => do
        mkLambdaFVars #[s, i] (← Machine.Meta.mkDecideOf.inst (mkApp2 P s i).headBeta)
      let check ← try
          mkAppOptM ``Machine.violatesB #[some r.σ, some r.ι, some next, some A, some G,
            some (← decides A), some (← decides G), some init, some i, some is]
        catch _ => throwError undecidable
      pure (check, fun accepted => mkAppM (if guarded then ``Machine.not_alwaysUnder_of_violatesB
        else ``Machine.not_always_of_violatesB) #[accepted])
    | some (φ, ltl) => do
      let some loop := v.loop | throwError "{message}\nthe counterexample is not a lasso"
      let ψ := ltl.toNnf true
      -- Atom `j` decided by `decide (p s i)`, with the proof that it does.
      let decided ← atoms.mapM fun p =>
        withLocalDeclD `s r.σ fun s => withLocalDeclD `i r.ι fun i => do
          let prop := (mkApp2 p s i).headBeta
          let dec ← try Machine.Meta.mkDecideOf prop catch _ => throwError undecidable
          return (← mkLambdaFVars #[s, i] dec, ← withLocalDeclD `v (mkConst ``True) fun v => do
            mkLambdaFVars #[s, i, v] (mkApp2 (mkConst ``decide_eq_true_iff) prop dec.appArg!))
      let bs ← mkListLit (← mkArrow r.σ (← mkArrow r.ι (mkConst ``Bool)))
        (decided.map (·.1)).toList
      let gs := v.rows.toList.map fun row => rowWord row (nI + 1) ψ.count
      let args := #[r.σ, r.ι, r.packS.inst, next, bs, init, i, is, toExpr loop, toExpr gs]
      let hatoms ← (reflectsProof (decided[·]!.2) φ).run' 0
      pure (mkAppN (mkConst ``Machine.lassoB) (args.push
          (mkApp2 (mkConst ``Smv.Ltl.toNnf) (toExpr true) (toExpr ltl))),
        fun accepted => pure (mkAppN (mkConst ``Machine.not_satisfies_of_lassoB)
          (args ++ #[φ, hatoms, accepted])))
  -- The kernel evaluates the check, in a theorem of its own so that a rejection is reported.
  let accepted ← try
      Machine.Meta.mkThm `_mc_hammer_trace (← mkEq check (toExpr true)) (← mkEqRefl (toExpr true))
    catch _ => throwError "mc-hammer rejected rIC3's counterexample to `{claim}`"
  return (← proof accepted, timings.push ("counterexample check", ← elapsedSince started))

/-- The constants `k` of the machines whose transition `k.next` the term `e` reads, as the
transition of a composition reads its parts'. -/
private def machineConsts (e : Expr) : MetaM (Array Name) := do
  let found ← IO.mkRef #[]
  e.forEachWhere (·.isAppOfArity ``Machine.next 3) fun x => do
    if let some k := x.appArg!.getAppFn.constName? then found.modify (·.push k)
  found.get

/-- A proof of `∀ s a, S.valid s = true → W s → A s a → I.valid a = true` for the packings `S` of
the state and `I` of the input and the box `W` of `within`: in valid states in the box, the
assumption keeps the input's numbers in their bounds, by `omega` or `grind`, with `defs`
unfolded. -/
private def inputsValid (defs : Array Name) (σ ι A : Expr) (r : Machine.Meta.Reflected) :
    MetaM Expr := do
  let (S, I, W) := (r.packS, r.packI, r.W)
  let validB (ty : Expr) (P : Machine.Meta.Packing) (x : Expr) :=
    mkEq (mkApp3 (mkConst ``Machine.Packable.valid) ty P.value x) (toExpr true)
  let type ← withLocalDeclD `s σ fun s => withLocalDeclD `a ι fun a => do
    mkForallFVars #[s, a] (← mkArrow (← validB σ S s) (← mkArrow (mkApp W s).headBeta
      (← mkArrow (mkApp2 A s a).headBeta (← validB ι I a))))
  let m ← mkFreshExprSyntheticOpaqueMVar (← Machine.Meta.unfoldValid defs
    (#[S, I] ++ r.packW?.toArray) type)
  let proved ← tryCatchRuntimeEx (do
    let goals ← (Elab.Term.TermElabM.run' <| Elab.Tactic.run m.mvarId! <|
      Elab.Term.withoutErrToSorry <| Elab.Tactic.evalTactic (← `(tactic|
        (intro s a hs hw h
         simp only [Bool.and_eq_true, decide_eq_true_eq] at *
         first | omega | grind))))
    return goals.isEmpty) fun _ => return false
  unless proved do
    throwError "mc_hammer bounds: neither `omega` nor `grind` proves that the assumption keeps \
      the numbers of the input in their bounds:{indentExpr (← m.mvarId!.getType)}"
  instantiateMVars m

/-- A proof of the claim `claim` of a goal about a machine `m : Machine σ ι`, or of its negation
(`negated`), unfolding `defs`, with the numbers in `bounds`, those of the state in `within`
too. -/
private def proveMachineClaim (defs : Array Name) (bounds within : List (String × Int × Int))
    (negated : Bool) (σ ι m : Expr) (claim : MachineClaim) : MetaM (Expr × Timings) := do
  let started ← IO.monoNanosNow
  let (init, next) ← Machine.Meta.machineArgs m
  -- A goal without an assumption has the assumption `fun _ _ => True`, an LTL goal also the
  -- guarantee.
  let top := Expr.lam `s σ (.lam `i ι (mkConst ``True) .default) .default
  let (G, A, guarded, ltl?, atoms) ← match claim with
    | .always A? G => pure (G, A?.getD top, A?.isSome, none, #[])
    | .satisfies φ => do
      let (ltl, atoms) ← (ltlAtoms φ).run #[]
      pure (top, top, false, some (φ, ltl), atoms)
  let heads := (#[next, G, A] ++ atoms).filterMap (·.getAppFn.constName?) ++
    (← machineConsts next)
  let defs := defs ++ heads.filter (!defs.contains ·)
  let r ← Machine.Meta.reflectMachine defs bounds within σ ι init next G A atoms
  let nS := mkNatLit r.packS.width
  let nI := mkNatLit r.packI.width
  let (circuitExpr, first) := match ltl? with
    | none => (mkApp3 (mkConst ``Machine.Netlist.toCircuit) nS nI r.netlistE,
        r.packI.width + 1)
    | some (_, ltl) => (mkApp4 (mkConst ``Machine.Netlist.toLiveCircuit) nS nI r.netlistE
          (mkApp2 (mkConst ``Smv.Ltl.toNnf) (toExpr true) (toExpr ltl)),
        r.packI.width + (ltl.toNnf true).count + 1)
  let circuit ← unsafe evalExpr Aiger.Circuit (mkConst ``Aiger.Circuit) circuitExpr
  let t : Target := ⟨circuitExpr, circuit⟩
  let timings := #[("reflect machine", ← elapsedSince started)]
  IO.println s!"mc_hammer machine: {r.packS.width} state bits, {r.packI.width} input bits, \
    {circuit.ands.size} ands"
  let claimText := match claim with
    | .always (some _) _ => "m.AlwaysUnder A G"
    | .always _ _ => "m.Always G"
    | .satisfies _ => "m.Satisfies φ"
  if negated then
    let (proof, more) ← refuteMachine r circuit t claimText init next A G guarded ltl? atoms
    return (proof, timings ++ more)
  let safety := ltl?.isNone
  -- Numbers of the input are valid only where the assumption bounds them.
  let validI ← if r.packI.ints.isEmpty then pure none else do
    unless guarded do
      throwError "mc_hammer: a number in the input needs an assumption that bounds it: state the \
        goal as `m.AlwaysUnder A G`"
    pure (some (← inputsValid defs σ ι A r))
  let pending ← startRun safety (← solverConfig) t
  -- An LTL goal over integers needs their bounds in every state: the safety circuit, whose bad bit
  -- (`G` is `True`) is a step that leaves them.
  let bounded := !safety && (!r.packS.ints.isEmpty || !within.isEmpty)
  let tS : Target ← if bounded then do
      let e := mkApp3 (mkConst ``Machine.Netlist.toCircuit) nS nI r.netlistE
      pure ⟨e, ← unsafe evalExpr Aiger.Circuit (mkConst ``Aiger.Circuit) e⟩
    else pure t
  let pendingS ← if bounded then startRun true (← solverConfig) tS else pure none
  let ctx ← readThe Meta.Context
  let coreCtx ← readThe Core.Context
  let coreState ← getThe Core.State
  let refutedBy (claim : String) (first : Nat) (circuit : Aiger.Circuit)
      (counterexample : Aiger.Counterexample) : IO (Option String) := do
    let explain := machineRefuted r first circuit claim counterexample
    match ← ((explain.run' ctx {}).run' coreCtx coreState).toBaseIO with
    | .ok text => return some text
    | .error _ => return none
  let (holds, more) ← finish safety t pending (refutedBy s!"`{claimText}`" first circuit)
  let mach := mkApp4 (mkConst ``Machine.mk) σ ι init next
  let rfl := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (toExpr true)
  let valid (s : Expr) := mkApp3 (mkConst ``Machine.Packable.valid) σ r.packS.inst s
  -- `m.AlwaysUnder A G'` from the safe circuit `holds`, `side` of `G ∧ valid ∧ W` (`A`, `G`
  -- given).
  let obeyed (A G holds : Expr) (side : Expr → MetaM Expr) (G' : Expr) : MetaM Expr := do
    let Gv ← withLocalDeclD `s σ fun s => withLocalDeclD `i ι fun i => do
      mkLambdaFVars #[s, i] (mkAnd (mkApp2 G s i).headBeta
        (mkAnd (← mkEq (valid s) (toExpr true)) (mkApp r.W s).headBeta))
    let pick ← withLocalDeclD `s σ fun s => withLocalDeclD `i ι fun i => do
      withLocalDeclD `h (mkApp2 Gv s i).headBeta fun h => do
        mkLambdaFVars #[s, i, h] (← side h)
    let validI ← match validI with
      | some v => pure v
      | none => withLocalDeclD `s σ fun s => withLocalDeclD `a ι fun a => do
        withLocalDeclD `hs (← mkEq (valid s) (toExpr true)) fun hs =>
        withLocalDeclD `hw (mkApp r.W s).headBeta fun hw =>
        withLocalDeclD `h (mkApp2 A s a).headBeta fun h => mkLambdaFVars #[s, a, hs, hw, h] rfl
    let hW := if within.isEmpty then mkConst ``True.intro else rfl
    let obeys := mkApp4 (mkConst ``Machine.Netlist.obeys_of_isSafe) nS nI r.netlistE holds
    let proof := mkAppN (mkConst ``Machine.alwaysUnder_of_obeys) #[σ, ι, r.packS.inst,
      r.packI.inst, init, next, A, G, r.W, r.netlistE, r.thmInit, r.thmNext, r.thmBad,
      r.thmConstr, rfl, hW, validI, obeys]
    return mkAppN (mkConst ``Machine.alwaysUnder_mono) #[σ, ι, mach, A, Gv, G', proof, pick]
  match ltl? with
  | some (φ, _) =>
    let atomProof (j : Nat) :=
      mkAppN (mkConst ``Machine.atomAt_iff) #[σ, ι, r.packS.inst, r.packI.inst, r.netlistE,
        mkNatLit j, atoms[j]!, r.thmAtoms[j]!]
    let hatoms ← (reflectsProof atomProof φ).run' 0
    let validG := Expr.lam `s σ (.lam `i ι (mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool)
      (valid (.bvar 1)) (toExpr true)) .default) .default
    let (validS, more') ← if bounded then do
        let (holdsS, more') ← finish true tS pendingS
          (refutedBy "the bounds of `mc_hammer bounds`" (r.packI.width + 1) tS.circuit)
        pure (mkApp5 (mkConst ``Machine.always_of_alwaysUnder) σ ι mach validG
          (← obeyed top top holdsS (fun h => do mkAppM ``And.left #[← mkAppM ``And.right #[h]])
            validG), more')
      else pure (mkAppN (mkConst ``Machine.always_valid) #[σ, ι, r.packS.inst, mach,
        .lam `a σ rfl .default], #[])
    return (mkAppN (mkConst ``Machine.satisfies_of_isLive) #[σ, ι, r.packS.inst, r.packI.inst,
      init, next, φ, r.netlistE, r.thmInit, r.thmNext, hatoms, validS, .lam `a ι rfl .default,
      holds], timings ++ more ++ more')
  | none =>
    let proof ← obeyed A G holds (fun h => mkAppM ``And.left #[h]) G
    let proof := if guarded then proof else mkApp5 (mkConst ``Machine.always_of_alwaysUnder) σ ι
      mach G proof
    return (proof, timings ++ more)

/-- The facts about `m` in the local context, with their proofs: the `H` of `m.Always H` and the
`ψ` of `m.Satisfies ψ`, closed. -/
private def machineFacts (m : Expr) : MetaM (Array (Expr × Expr) × Array (Expr × Expr)) := do
  let mut always := #[]
  let mut satisfies := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    match_expr ← instantiateMVars d.type with
    | Machine.Always _ _ m' H =>
      if !H.hasFVar && (← withReducible (isDefEq m' m)) then always := always.push (H, d.toExpr)
    | Machine.Satisfies _ _ m' ψ =>
      if !ψ.hasFVar && (← withReducible (isDefEq m' m)) then
        satisfies := satisfies.push (ψ, d.toExpr)
    | _ => pure ()
  return (always, satisfies)

/-- `proveMachineClaim` with the facts about `m` (`machineFacts`) for a claim that is not negated:
each `H` of `m.Always H` joins the assumption of `G` (`Machine.alwaysUnder_of_and`), or is the
antecedent `G H` of `φ`, as each `ψ` of `m.Satisfies ψ` is (`Machine.satisfies_of_implies`). -/
private def proveWithFacts (defs : Array Name) (bounds within : List (String × Int × Int))
    (negated : Bool) (σ ι m : Expr) (claim : MachineClaim) : MetaM (Expr × Timings) := do
  let (always, satisfies) ← if negated then pure (#[], #[]) else machineFacts m
  let lam (body : Expr → Expr → Expr) : Expr :=
    .lam `s σ (.lam `i ι (body (.bvar 1) (.bvar 0)) .default) .default
  match claim with
  | .always A? G =>
    if always.isEmpty then return ← proveMachineClaim defs bounds within negated σ ι m claim
    -- `As[k + 1]` is `As[k]` and the `k`th fact.
    let As := always.foldl (init := #[A?.getD (lam fun _ _ => mkConst ``True)]) fun As (H, _) =>
      As.push (lam fun s i => mkApp2 (mkConst ``And) (mkApp2 As.back! s i) (mkApp2 H s i))
    let (proof, timings) ←
      proveMachineClaim defs bounds within false σ ι m (.always (some As.back!) G)
    let proof := (always.zipIdx).foldr (init := proof) fun ((H, h), k) proof =>
      mkAppN (mkConst ``Machine.alwaysUnder_of_and) #[σ, ι, m, As[k]!, H, G, proof, h]
    return (if A?.isSome then proof else
      mkApp5 (mkConst ``Machine.always_of_alwaysUnder) σ ι m G proof, timings)
  | .satisfies φ =>
    let facts := always.map (fun (H, h) =>
        let ψ := mkApp3 (mkConst ``Machine.Ltl.always) σ ι
          (mkApp3 (mkConst ``Machine.Ltl.atom) σ ι H)
        (ψ, mkApp4 (mkConst ``Iff.mpr) (mkApp4 (mkConst ``Machine.Satisfies) σ ι m ψ)
          (mkApp4 (mkConst ``Machine.Always) σ ι m H)
          (mkApp4 (mkConst ``Machine.satisfies_always_iff) σ ι m H) h)) ++ satisfies
    let φ' := facts.foldr (fun (ψ, _) φ => mkApp4 (mkConst ``Machine.Ltl.implies) σ ι ψ φ) φ
    let (proof, timings) ← proveMachineClaim defs bounds within negated σ ι m (.satisfies φ')
    -- `rest` is `φ'` without the antecedents of the facts used so far.
    let (proof, _) := facts.foldl (init := (proof, φ')) fun (proof, rest) (ψ, h) =>
      let rest' := rest.appArg!
      (mkAppN (mkConst ``Machine.satisfies_of_implies) #[σ, ι, m, ψ, rest', proof, h], rest')
    return (proof, timings)

/-- A proof of `goal`, a claim about a composition, by `lemma` (`Machine/Compose.lean`) from the
hypothesis `h` about its machine, and from the claim about the component that the lemma asks for,
if it asks for one, proved by `prove`; `none` if `h` or `goal` does not fit the lemma. -/
private def composeBy? (prove : Expr → Expr → Expr → MachineClaim → MetaM (Expr × Timings))
    (lemma : Name) (h : LocalDecl) (goal : Expr) : MetaM (Option (Expr × Timings)) := do
  let (args, binders, concl) ← forallMetaTelescope (← inferType (mkConst lemma))
  let explicit := (args.zip binders).filterMap fun (x, b) => if b.isExplicit then x else none
  unless ← isDefEq (← inferType explicit[0]!) h.type <&&> isDefEq concl goal do return none
  explicit[0]!.mvarId!.assign h.toExpr
  let mut timings := #[]
  if let some side := explicit[1]? then
    let some (_, σ, ι, c, claim) ← machineGoal? (← instantiateMVars (← inferType side))
      | return none
    IO.println s!"mc_hammer machine: the context is {h.userName}, checking the component"
    let (proof, t) ← prove σ ι c claim
    side.mvarId!.assign proof
    timings := t
  return some (← instantiateMVars (mkAppN (mkConst lemma) args), timings)

/-- A proof of the claim `claim` about `m.compose c om oc` that reads `m`'s part, from a hypothesis
about `m` and, if it assumes something of `m`'s input, `c.feed om`, the component fed `m`'s state,
meeting that assumption, proved by `prove` (`Machine.alwaysUnder_compose`,
`Machine.satisfies_compose`, and their forms for a hypothesis without an assumption). -/
private def proveComposed? (prove : Expr → Expr → Expr → MachineClaim → MetaM (Expr × Timings))
    (σ ι mc : Expr) (claim : MachineClaim) : MetaM (Option (Expr × Timings)) := do
  unless (← whnfR mc).isAppOf ``Machine.compose do return none
  let top := Expr.lam `s σ (.lam `i ι (mkConst ``True) .default) .default
  let goal := match claim with
    | .always A? G => mkApp5 (mkConst ``Machine.AlwaysUnder) σ ι mc (A?.getD top) G
    | .satisfies φ => mkApp4 (mkConst ``Machine.Satisfies) σ ι mc φ
  for h in ← getLCtx do
    if h.isImplementationDetail then continue
    for lemma in [``Machine.alwaysUnder_compose, ``Machine.alwaysUnder_compose_of_always,
        ``Machine.satisfies_compose, ``Machine.satisfies_compose_of] do
      let some (proof, timings) ← composeBy? prove lemma h goal | continue
      let .always none G := claim | return some (proof, timings)
      return some (mkApp5 (mkConst ``Machine.always_of_alwaysUnder) σ ι mc G proof, timings)
  return none

/-- A proof of the claim `claim` of a goal about a machine `m : Machine σ ι`, or of its negation
(`negated`), unfolding `defs`, with the numbers in `bounds` and `within` and the facts about `m`
in the local context (`proveWithFacts`); a composition from its context proved apart
(`proveComposed?`); `m.Satisfies (always (atom p))` as `m.Always p`
(`Machine.satisfies_always_iff`), whose safety circuit has no tableau. -/
partial def proveMachineGoal (defs : Array Name) (bounds within : List (String × Int × Int))
    (negated : Bool) (σ ι m : Expr) (claim : MachineClaim) : MetaM (Expr × Timings) := do
  if !negated then
    if let some proved ← proveComposed? (proveMachineGoal defs bounds within false) σ ι m claim then
      return proved
  if let .satisfies φ := claim then
    let φ ← whnf φ
    if φ.isAppOfArity ``Machine.Ltl.always 3 then
      let a ← whnf φ.appArg!
      if a.isAppOfArity ``Machine.Ltl.atom 3 then
        let (proof, timings) ←
          proveWithFacts defs bounds within negated σ ι m (.always none a.appArg!)
        let iff := mkApp4 (mkConst ``Machine.satisfies_always_iff) σ ι m a.appArg!
        return (← if negated then mkAppM ``mt #[← mkAppM ``Iff.mp #[iff], proof]
          else mkAppM ``Iff.mpr #[iff, proof], timings)
  proveWithFacts defs bounds within negated σ ι m claim

end MCHammer
