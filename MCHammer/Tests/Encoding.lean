import MCHammer

/-! # Encoding tests

`Aig` folding and sharing, expressions on an `Aig` (`Smv.Bits`) under every assignment, the shapes
of the CNFs of `Cnf` and their dense numbering, and every case checked for every input assignment
against CaDiCaL. -/

namespace MCHammer.Tests.Encoding

open MCHammer.Aig Std.Sat

/-- Roots over `inputs` atoms; the exhaustive check encodes each root and its negation. -/
private structure Case where
  name : String
  aig : Aig
  roots : Array Nat

/-- Atom `i` is literal `2 * (i + 1)`. -/
private def makeCase (name : String) (inputs : Nat) (build : Array Nat → StateM Aig (Array Nat)) :
    Case :=
  let (roots, aig) := build ((Array.range inputs).map fun i => 2 * (i + 1)) { base := inputs }
  ⟨name, aig, roots⟩

private def require (condition : Bool) (message : String) : IO Unit :=
  unless condition do throw (IO.userError message)

private def view (test : Case) : Cnf.View test.aig := Cnf.view test.aig test.roots

private def cnf (test : Case) (root : Nat) : Array (List (Literal Nat)) :=
  (Cnf.encode (view test) root).clauses.map (·.literals)

/-- The gates' values, computed in order: the reference semantics of the tests. -/
private def values (aig : Aig) (atoms : Nat → Bool) : Array Bool :=
  let lit (vs : Array Bool) (l : Nat) := vs[l / 2]! ^^ (l % 2 == 1)
  aig.gates.foldl (fun vs g => vs.push (lit vs g.1 && lit vs g.2))
    ((Array.range (aig.base + 1)).map fun v => v != 0 && atoms v)

/-- Constants and identities fold, equal gates are shared, and a stale `table` entry is checked. -/
private def builderTests : IO Unit := do
  let x := 2
  let y := 4
  let fold (name : String) (build : StateM Aig (List Nat)) (expected : List Nat) := do
    let (lits, aig) := build { base := 2 }
    require (lits == expected && aig.gates.isEmpty) s!"{name}: expected {expected}, got {lits}"
  fold "AND constants" ([0, 1].flatMapM fun a => [0, 1].mapM (mkAnd a)) [0, 0, 0, 1]
  fold "XOR constants" ([0, 1].flatMapM fun a => [0, 1].mapM (mkXor a)) [0, 1, 1, 0]
  fold "ITE constants" ([0, 1].flatMapM fun c => [0, 1].flatMapM fun t => [0, 1].mapM (mkIte c t))
    [0, 1, 0, 1, 0, 0, 1, 1]
  fold "AND identities"
    ([mkAnd 0 x, mkAnd x 0, mkAnd 1 x, mkAnd x 1, mkAnd x (neg x), mkAnd (neg x) x,
      mkAnd x x].mapM id)
    [0, 0, x, x, 0, 0, x]
  fold "XOR identities"
    ([mkXor 0 x, mkXor x 0, mkXor 1 x, mkXor x 1, mkXor x x, mkXor x (neg x)].mapM id)
    [x, x, neg x, neg x, 0, 1]
  fold "ITE identities" ([mkIte 0 x y, mkIte 1 x y, mkIte y x x, mkIte x 1 0, mkIte x 0 1].mapM id)
    [y, x, x, x, neg x]
  fold "deep identity chain" ((List.replicate 256 1).foldlM mkAnd x <&> ([·])) [x]
  let (lits, aig) := [mkAnd x y, mkAnd y x, mkAnd x y].mapM id { base := 2 }
  require (lits == [6, 6, 6] && aig.gates == #[(y, x)]) "equal gates not shared"
  let stale : Aig := { base := 2, table := ({} : Std.HashMap _ _).insert (y, x) 7 }
  let (lit, aig) := mkAnd x y stale
  require (lit == 6 && aig.gates == #[(y, x)]) "stale table entry trusted"
  require (aig.ordered && !({ base := 1, gates := #[(4, 2)] } : Aig).ordered) "ordered is wrong"

/-- `¬(c ∧ t) ∧ ¬(¬c ∧ e)` with the operands in the order `mkAnd` would not use. -/
private def iteSwapped (c t e : Nat) (left right : Bool) : StateM Aig Nat := fun aig =>
  let gate (a b : Nat) (swap : Bool) (aig : Aig) := if swap then gate b a aig else gate a b aig
  let (p, aig) := gate c t left aig
  let (q, aig) := gate (neg c) e right aig
  let (r, aig) := gate (neg p) (neg q) false aig
  (neg r, aig)

/-- Structural cases; each also checks its expected CNF. -/
private def shapeTests : IO (Array Case) := do
  let run := makeCase "run of four" 4 fun xs => do
    pure #[← all xs.toList]
  require (cnf run run.roots[0]! == #[[(2, false), (1, false), (3, false), (4, false)]])
    s!"four-input run not one clause: {cnf run run.roots[0]!}"
  require (cnf run (neg run.roots[0]!) == #[[(2, true)], [(1, true)], [(3, true)], [(4, true)]])
    s!"four-input run not four units: {cnf run (neg run.roots[0]!)}"
  let three := makeCase "run of three" 3 fun xs => do pure #[← all xs.toList]
  require (cnf three three.roots[0]! == #[[(2, false), (1, false), (3, false)]])
    s!"three-input run not one clause: {cnf three three.roots[0]!}"
  -- A run gate used twice stays a gate.
  let shared := makeCase "shared run gate" 3 fun xs => do
    let a ← mkAnd xs[0]! xs[1]!
    pure #[← mkAnd a xs[2]!, a]
  require (cnf shared shared.roots[0]! ==
      #[[(4, false), (3, false)], [(4, true), (2, false), (1, false)]])
    s!"shared gate absorbed: {cnf shared shared.roots[0]!}"
  -- Polarities: `¬(x ∧ y)` and `z` are required false, so only `(x ∧ y) → g` is needed.
  let pg := makeCase "polarities" 3 fun xs => do
    pure #[← mkOr (← mkAnd xs[0]! xs[1]!) xs[2]!]
  require
    (cnf pg pg.roots[0]! == #[[(4, false)], [(3, false)], [(4, true), (2, false), (1, false)]])
    s!"polarities not used: {cnf pg pg.roots[0]!}"
  -- The cone of influence: the other root's gate is not encoded.
  let cones := makeCase "separate cones" 4 fun xs => do
    pure #[← mkAnd xs[0]! xs[1]!, ← mkAnd xs[2]! xs[3]!]
  require (cnf cones cones.roots[0]! == #[[(2, false), (1, false)]])
    s!"other cone encoded: {cnf cones cones.roots[0]!}"
  -- ITEs and XORs in every operand order: two clauses over the inputs, no product gates.
  let mut macros := #[]
  for left in [false, true] do
    for right in [false, true] do
      for (name, inputs, build) in [
          ("ITE", 3, fun (xs : Array Nat) => iteSwapped xs[0]! xs[1]! xs[2]! left right),
          ("XOR", 2, fun xs => iteSwapped xs[0]! xs[1]! (neg xs[1]!) left right),
          ("ITE, inverted inputs", 3,
            fun xs => iteSwapped (neg xs[2]!) (neg xs[0]!) xs[1]! left right)] do
        let test := makeCase s!"{name} {left} {right}" inputs fun xs => return #[← build xs]
        let root := test.roots[0]!
        require ((view test).defs[root / 2 - (inputs + 1)]! matches .ite ..)
          s!"{test.name}: not recognized"
        require ((cnf test root).size == 2 && (cnf test (neg root)).size == 2)
          s!"{test.name}: product gates encoded"
        macros := macros.push test
  let long := makeCase "long run" 1024 fun xs => do pure #[← all xs.toList]
  let clauses := cnf long long.roots[0]!
  require (clauses.size == 1 && clauses[0]!.length == 1024) "long run not one clause"
  let constants := makeCase "constant roots" 1 fun xs => pure #[0, 1, xs[0]!]
  require (cnf constants 1 == #[[]] && cnf constants 0 == #[[(0, false)]] &&
    cnf constants 2 == #[[(1, false)]]) "constant or atom root"
  return #[run, three, shared, pg, cones, constants] ++ macros

/-- Cases with repeated and complementary run inputs and mixed polarities. -/
private def mixedTests : Array Case :=
  #[makeCase "run duplicates" 2 (fun xs => do
      pure #[← mkAnd (← mkAnd (← mkAnd xs[0]! xs[1]!) xs[0]!) xs[1]!]),
    makeCase "run complement" 3 (fun xs => do
      let b ← mkAnd (← mkAnd xs[0]! xs[1]!) xs[2]!
      pure #[← mkAnd (← mkAnd b xs[0]!) (neg xs[1]!)]),
    makeCase "shared, both polarities" 3 (fun xs => do
      let s ← mkAnd xs[0]! xs[1]!
      pure #[← mkAnd (← mkAnd s xs[2]!) (← mkOr (neg s) xs[2]!)]),
    makeCase "ITE branches" 2 (fun xs => do
      [mkIte xs[0]! 0 xs[1]!, mkIte xs[0]! xs[1]! 0, mkIte xs[0]! 1 xs[1]!, mkIte xs[0]! xs[1]! 1,
        mkIte xs[0]! (neg xs[1]!) xs[1]!].toArray.mapM id),
    makeCase "nested ITE and XOR" 3 (fun xs => do
      pure #[← mkAnd (← mkXor (neg xs[0]!) xs[1]!)
        (← mkIte (neg xs[0]!) (neg xs[1]!) (neg xs[2]!))])]

section Expressions

open MCHammer.Smv (Expr SVal Enc)

/-- Names `0` (`-3..4`), `1` (Boolean), and `2` (`0..7`), stored in atoms `1 … 7`. -/
private def env : Smv.Name → SVal
  | 0 => ⟨-3, [2, 4, 6]⟩
  | 1 => ⟨0, [8]⟩
  | _ => ⟨0, [10, 12, 14]⟩

private def x : Expr := .var 0
private def y : Expr := .var 1
private def z : Expr := .var 2

/-- Every operator, with constant and symbolic operands. -/
private def exprs : List Expr :=
  [.bin .add x z, .bin .sub x z, .bin .mul x z, .bin .div x z, .bin .mod x z,
    .bin .mul x (.const (-3)), .bin .div x (.const 2), .bin .mod (.const 7) x, .bin .div z x,
    .bin .lt x z, .bin .le z x, .bin .eq x (.const (-2)), .bin .eq (.bin .add x (.const 3)) z,
    .bin .lt (.const 5) z, .un .not y, .un .not x, .un .neg x, .bin .and y (.bin .lt x z),
    .bin .or y x, .bin .xor y (.bin .eq x z), .bin .implies x y, .bin .iff y z,
    .ite (.bin .lt x (.const 0)) (.bin .mul x x) (.bin .sub z (.const 7)),
    .ite y (.const 3) (.const (-2)), .bin .add (.const 5) (.const (-9))]

/-- A table defining name `3` that tests `x` against constants. -/
private def table : Expr :=
  .ite (.bin .eq x (.const (-3))) (.bin .eq (.next 3) (.const 1))
    (.ite (.bin .and y (.bin .eq x (.const 2))) (.bin .eq (.next 3) z)
      (.ite (.bin .eq (.const 0) x) (.bin .lt (.next 3) (.next 3))
        (.ite y (.bin .eq (.next 3) x) (.bin .eq (.next 3) (.const 0)))))

/-- The value and fit of `r` in `enc` agree with the optional value `o`. -/
private def encodes (enc : Enc) (vs : Array Bool) (o : Option Int) (r : List Nat × Nat) : Bool :=
  let σ := fun i => vs[i]!
  let ok := Aiger.Lit.eval σ r.2
  r.1.length == enc.width && match o with
  | some v => ok == decide (enc.lo ≤ v ∧ v < enc.lo + 2 ^ enc.width) &&
      (!ok || enc.lo + bitsVal σ r.1 == v)
  | none => !ok

/-- Values, truths, codes, and split definitions under every assignment of the names, and a
chain of shared subexpressions translated and simplified once per node. -/
private def exprTests : IO Unit := do
  let enc : Enc := ⟨-1, 2⟩
  let build : StateM Aig
      (List (SVal × Nat × (List Nat × Nat)) × (List Nat × Nat) × (List Nat × Nat)) := do
    let vals ← exprs.mapM fun e => do
      return (← e.mkVal env env, ← e.mkLit env env, ← e.mkCode enc env env)
    let split ← table.mkSplitCode ⟨-3, 3⟩ env env [0, 2]
    let whole ← table.mkDefCode ⟨-3, 3⟩ env env
    return (vals, split, whole)
  let ((vals, split, whole), aig) := build { base := 7 }
  require aig.ordered "expression gates not ordered"
  for mask in [:2 ^ 7] do
    let vs := values aig fun v => mask.testBit (v - 1)
    let σ := fun i => vs[i]!
    let s : Smv.State := fun n => (env n).eval σ
    for (e, (v, l, c)) in exprs.zip vals do
      let expected := e.eval s s
      require (v.eval σ == expected && Aiger.Lit.eval σ l == Smv.truth expected &&
        encodes enc vs (some expected) c) s!"{repr e}: wrong under assignment {mask}"
    let o := table.defValue s s
    require (encodes ⟨-3, 3⟩ vs o split && encodes ⟨-3, 3⟩ vs o whole)
      s!"table: wrong under assignment {mask}"
  let chain := (List.range 200).foldl (fun e _ =>
    .bin .or (.bin .and e y) (.bin .and (.un .not e) (.bin .lt x z))) x
  let (_, aig) := chain.mkVal env env { base := 7 }
  require (aig.gates.size < 2000) s!"shared chain: {aig.gates.size} gates"
  let fixed := chain.simplify (fun n => if n = 1 then some (.const 1) else none) fun _ => none
  for mask in [:2 ^ 7] do
    let s : Smv.State := fun n => (env n).eval fun v => mask.testBit (v - 1)
    require (fixed.eval s s == chain.eval (fun n => if n = 1 then 1 else s n) s)
      s!"shared chain simplified wrong under assignment {mask}"

end Expressions

/-- Every root of `test` and its negation under every input assignment: UNSAT exactly when the
root is true. -/
private def checkCase (config : SolverConfig) (test : Case) : IO Nat := do
  let mut count := 0
  for root in test.roots.flatMap fun r => #[r, neg r] do
    let clauses := cnf test root
    for mask in [:2 ^ test.aig.base] do
      let atom := fun v => mask.testBit (v - 1)
      let vs := values test.aig atom
      let expected := vs[root / 2]! ^^ (root % 2 == 1)
      let constrained := (List.range test.aig.base).foldl
        (fun cs i => cs.push [(i + 1, atom (i + 1))]) clauses
      let cnf : CNF Nat := ⟨constrained.map .ofLiterals⟩
      match ← solve config cnf with
      | .ok proof =>
          require (expected && LRAT.verifyCert cnf proof)
            s!"false or unchecked UNSAT: {test.name}, root {root}, assignment {mask}"
      | .error (.satisfiable _) =>
          require (!expected) s!"false SAT: {test.name}, root {root}, assignment {mask}"
      | .error error => throw (IO.userError s!"{test.name}, assignment {mask}: {error}")
      count := count + 1
  return count

def run : IO Unit := do
  builderTests
  exprTests
  let sparse : CNF Nat :=
    ⟨#[.ofLiterals [(10000, true)], .ofLiterals [(10000, false), (99999, true)]]⟩
  require ((Cnf.compact sparse 100000).1.clauses.map (·.literals) ==
      #[[(0, true)], [(0, false), (1, true)]] &&
    (Cnf.compact sparse 99999).1.clauses == sparse.clauses) "CNF variables not densely numbered"
  let tests := (← shapeTests) ++ mixedTests
  let config ← (← SolverConfig.resolveExecutable {} "").resolveProofOptions
  let mut count := 0
  for test in tests do
    count := count + (← checkCase config test)
  IO.println s!"passed AIG and CNF shape tests and {count} exhaustive SAT/UNSAT checks"

end MCHammer.Tests.Encoding
