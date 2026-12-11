import MCHammer.ModelCheck.Circuit
import MCHammer.ModelCheck.Reify
import MCHammer.Smv.Quote
import MCHammer.Machine.Transfer

/-!
# Goals about Lean machines

`m.Always G` and `m.AlwaysUnder A G` for a machine `m` that unfolds to `Machine.mk init next` over
bit-representable state and input types (`Machine.Packable`):

1. `Machine.Meta.reflectMachine` reflects the machine, the guarantee, and the assumption into a
   compiled `Netlist` and its reflection lemmas, unfolding the definitions that `mc_hammer [defs]`
   names and the head constants of `next`, `G` and `A`;
2. rIC3 checks the circuit `Netlist.toCircuit N` as a circuit's `IsSafe` goal
   (`ModelCheck/Circuit`);
3. `Netlist.obeys_of_isSafe` and `Machine.alwaysUnder_of_obeys` carry the circuit's safety back to
   `m`, `Machine.always_of_alwaysUnder` for a goal without an assumption.

Both need the states and inputs of every run valid in their packing: for an `Int` or `Nat`
field, inside the interval that `mc_hammer bounds [("path", lo, hi), …]` gives it. The circuit's
bad bit also fires on a step that leaves an interval, so rIC3 proves the bounds of the state with
the guarantee. The assumption of `m.AlwaysUnder A G` must keep the input in its intervals (`omega`
or `grind`). Without numbers, every value is valid.

A counterexample is reported as an error that lists the trace's states and inputs, decoded into
the machine's types when they have a `Repr` instance.
-/

open Lean
open Lean.Meta

namespace MCHammer

/-- The state and input types, the machine, the assumption (`none` for `Always`), and the
guarantee of a goal `m.Always G` or `m.AlwaysUnder A G`, after its `let`s, if it is one. -/
def machineGoal? (goal : Expr) : MetaM (Option (Expr × Expr × Expr × Option Expr × Expr)) := do
  match_expr ← whnfCore (← zetaReduce (← whnfCore goal)) with
  | Machine.Always σ ι m G => return some (σ, ι, m, none, G)
  | Machine.AlwaysUnder σ ι m A G => return some (σ, ι, m, some A, G)
  | _ => return none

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

/-- Explain a counterexample of the circuit of the reflection `r` that refutes the goal `claim`,
listing the trace's cycles. -/
private def machineRefuted (r : Machine.Meta.Reflected) (circuit : Aiger.Circuit)
    (claim : String) (counterexample : Aiger.Counterexample) : MetaM String := do
  match violation circuit counterexample with
  | .error error => return s!"rIC3 found a counterexample, so {claim} cannot be proved; \
      mc-hammer could not check it: {error}"
  | .ok v =>
    let mut lines := #[]
    for (row, k) in v.rows.toList.zipIdx do
      lines := lines.push s!"  cycle {k}: state \
        {← showPacked r.σ r.packS (rowWord row (r.packI.width + 1) r.packS.width)}, \
        input {← showPacked r.ι r.packI (rowWord row 1 r.packI.width)}"
    let how := s!"The guarantee fails in the last cycle{if r.packS.ints.isEmpty then "" else
      s!", or the next state leaves the bounds of `mc_hammer bounds`\
        {if r.packW?.isSome then " or its box `within`" else ""}"}, the assumption (if any) \
      holding up to it"
    return s!"rIC3 found a run that violates the property, so {claim} cannot be proved. \
      {how}:\n{"\n".intercalate lines.toList}"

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

/-- A proof of a goal `m.AlwaysUnder A G` (`A? = some A`) or `m.Always G` about a machine
`m : Machine σ ι`, unfolding `defs`, with the numbers in `bounds`, those of the state in `within`
too. -/
def proveMachineGoal (defs : Array Name) (bounds within : List (String × Int × Int))
    (σ ι m : Expr) (A? : Option Expr) (G : Expr) : MetaM (Expr × Timings) := do
  let started ← IO.monoNanosNow
  let (init, next) ← Machine.Meta.machineArgs m
  -- A goal without an assumption has the assumption `fun _ _ => True`.
  let A := A?.getD (Expr.lam `s σ (.lam `i ι (mkConst ``True) .default) .default)
  let guarded := A?.isSome
  let heads := #[next, G, A].filterMap (·.getAppFn.constName?)
  let defs := defs ++ heads.filter (!defs.contains ·)
  let r ← Machine.Meta.reflectMachine defs bounds within σ ι init next G A
  let nS := mkNatLit r.packS.width
  let nI := mkNatLit r.packI.width
  let circuitExpr := mkApp3 (mkConst ``Machine.Netlist.toCircuit) nS nI r.netlistE
  let circuit ← unsafe evalExpr Aiger.Circuit (mkConst ``Aiger.Circuit) circuitExpr
  let t : Target := ⟨circuitExpr, circuit⟩
  let timings := #[("reflect machine", ← elapsedSince started)]
  IO.println s!"mc_hammer machine: {r.packS.width} state bits, {r.packI.width} input bits, \
    {circuit.ands.size} ands"
  let claimText := if guarded then "m.AlwaysUnder A G" else "m.Always G"
  -- Numbers of the input are valid only where the assumption bounds them.
  let validI ← if r.packI.ints.isEmpty then pure none else do
    unless guarded do
      throwError "mc_hammer: a number in the input needs an assumption that bounds it: state the \
        goal as `m.AlwaysUnder A G`"
    pure (some (← inputsValid defs σ ι A r))
  let pending ← startRun true (← solverConfig) t
  let ctx ← readThe Meta.Context
  let coreCtx ← readThe Core.Context
  let coreState ← getThe Core.State
  let refutedBy (counterexample : Aiger.Counterexample) : IO (Option String) := do
    let explain := machineRefuted r circuit s!"`{claimText}`" counterexample
    match ← ((explain.run' ctx {}).run' coreCtx coreState).toBaseIO with
    | .ok text => return some text
    | .error _ => return none
  let (holds, more) ← finish true t pending refutedBy
  let mach := mkApp4 (mkConst ``Machine.mk) σ ι init next
  let rfl := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (toExpr true)
  let valid (s : Expr) := mkApp3 (mkConst ``Machine.Packable.valid) σ r.packS.inst s
  -- `G ∧ valid ∧ W`, which the circuit's safety gives, implies `G`.
  let Gv ← withLocalDeclD `s σ fun s => withLocalDeclD `i ι fun i => do
    mkLambdaFVars #[s, i] (mkAnd (mkApp2 G s i).headBeta
      (mkAnd (← mkEq (valid s) (toExpr true)) (mkApp r.W s).headBeta))
  let pick ← withLocalDeclD `s σ fun s => withLocalDeclD `i ι fun i => do
    withLocalDeclD `h (mkApp2 Gv s i).headBeta fun h => do
      mkLambdaFVars #[s, i, h] (← mkAppM ``And.left #[h])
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
  let proof := mkAppN (mkConst ``Machine.alwaysUnder_mono) #[σ, ι, mach, A, Gv, G, proof, pick]
  let proof := if guarded then proof else mkApp5 (mkConst ``Machine.always_of_alwaysUnder) σ ι
    mach G proof
  return (proof, timings ++ more)

end MCHammer
