module

public import MCHammer.Aig
public import MCHammer.Aiger.Parser
public import MCHammer.Aiger.Packed

@[expose] public section

/-!
# Checker input

A model, a witness circuit, and the witness's Certifaiger metadata: shared mappings (a witness
literal that represents a model literal) and interventions (the witness reads `target` as `source`
in the next state of an edge); `none` selects Certifaiger's defaults. `Input.ofParsed` reads them
from parsed files, and `PackedInput` is the form `mc_hammer` writes into terms.

`Input.validate` rejects what the obligations are not built for: circuits not in binary AIGER order
(`Circuit.binary`, into which the reader puts ASCII files) or with literals out of range, liveness
properties of different shapes, metadata out of range or sharing a model variable twice, and
witness resets that are not stratified. `Input.eligible` adds what the soundness proof needs:
shared witness literals of distinct inputs and latches, and witness resets `0`, `1`, or the latch
itself. Each check is a `Bool`; `validate_spec` and `eligible_spec` give the facts the proofs use.
-/

namespace MCHammer

open Aiger

namespace Aiger.Circuit

/-- Every latch, output, constraint, and property literal names a variable of `c`. -/
def inRange (c : Circuit) : Bool :=
  let ok (l : Lit) := l ≤ 2 * c.maxVar + 1
  c.latches.all (fun l => ok l.next && ok l.reset) && c.outputs.all ok && c.bad.all ok &&
    c.constraints.all ok && c.justice.all (·.all ok) && c.fairness.all ok

/-- The reset dependencies of `c` (of a latch on its reset literal unless it resets to itself, of a
gate on its inputs) have no cycle; Kahn's algorithm. Certifaiger requires it; in binary order,
`Input.eligible` implies it. -/
def resetsStratified (c : Circuit) : Bool := Id.run do
  let n := c.maxVar + 1
  let edges :=
    (c.ands.toList.flatMap fun g => [(g.lhs / 2, g.rhs0 / 2), (g.lhs / 2, g.rhs1 / 2)]) ++
    c.latches.toList.filterMap fun l =>
      if l.reset = l.current then none else some (l.current / 2, l.reset / 2)
  let mut incoming := Array.replicate n 0
  let mut outgoing : Array (List Nat) := Array.replicate n []
  for (a, b) in edges do
    incoming := incoming.modify b (· + 1)
    outgoing := outgoing.modify a (b :: ·)
  let mut ready := (List.range n).filter (incoming[·]? == some 0)
  let mut visited := 0
  for _ in [0:n] do
    let a :: rest := ready | break
    ready := rest
    visited := visited + 1
    for b in outgoing[a]?.getD [] do
      incoming := incoming.modify b (· - 1)
      if incoming[b]? == some 0 then ready := b :: ready
  return visited == n && edges.all fun (a, b) => a < n && b < n

end Aiger.Circuit

namespace Obligations

/-- Mark `x` seen, failing if it was seen or is not below the size of `seen`. -/
def mark (seen : Option (Array Bool)) (x : Nat) : Option (Array Bool) :=
  seen.bind fun s => if s[x]?.getD true then none else some (s.set! x true)

/-- No two of `xs` are equal, and all are below `n`. -/
def distinct (xs : Array Nat) (n : Nat) : Bool :=
  (xs.foldl mark (some (Array.replicate n false))).isSome

private theorem mark_none (zs : List Nat) : zs.foldl mark none = none := by
  induction zs with
  | nil => rfl
  | cons _ _ ih => exact ih

private theorem distinct_spec {xs : Array Nat} {n : Nat} (h : distinct xs n = true) :
    xs.toList.Nodup := by
  suffices key : ∀ (zs : List Nat) (s : Array Bool), (zs.foldl mark (some s)).isSome →
      zs.Nodup ∧ ∀ z ∈ zs, s[z]? = some false by
    rw [distinct, ← Array.foldl_toList] at h
    exact (key _ _ h).1
  intro zs
  induction zs with
  | nil => simp
  | cons z zs ih =>
    intro s hok
    simp only [List.foldl_cons, mark, Option.bind_some] at hok
    split at hok
    next => simp [mark_none] at hok
    next hz =>
      have := ih _ hok
      grind

/-- A witness literal and the model literal it represents. -/
structure SharedMapping where
  witness : Lit
  model : Lit

/-- An edge intervention: the witness reads `target` as `source` in the next state. -/
structure Intervention where
  source : Lit
  target : Lit

/-- The checker's input; `none` selects Certifaiger's default metadata. -/
structure Input where
  model : Circuit
  witness : Circuit
  shared : Option (Array SharedMapping) := none
  interventions : Option (Array Intervention) := none

namespace Input

/-- The shared mappings; by default (Certifaiger's) inputs and latches paired by position. -/
def selectedShared (input : Input) : Array SharedMapping :=
  input.shared.getD <|
    input.model.inputs.zipWith (fun m w => { witness := w, model := m }) input.witness.inputs ++
      input.model.latches.zipWith (fun m w => { witness := w.current, model := m.current })
        input.witness.latches

/-- The interventions; by default (Certifaiger's) each latch whose next-state literal is not
constant has that literal read as the latch in the next state. -/
def selectedInterventions (input : Input) : Array Intervention :=
  input.interventions.getD <| input.witness.latches.filterMap fun l =>
    if l.next / 2 = 0 then none else some { source := l.current, target := l.next }

/-- The checker input for a parsed model and certificate. The model literals of the shared
mappings are in the model file's numbering, which `Aiger.Parsed.canon` maps to the circuit's. -/
def ofParsed (model witness : Aiger.Parsed) : Input :=
  { model := model.circuit
    witness := witness.circuit
    shared := witness.shared.map (·.map fun (w, m) => { witness := w, model := model.canon m })
    interventions := witness.interventions.map (·.map fun (s, t) => { source := s, target := t }) }

/-- Model and witness have as many fairness constraints and justice properties, and as many
literals in each justice property. -/
def sameLiveness (input : Input) : Bool :=
  input.model.fairness.size == input.witness.fairness.size &&
    input.model.justice.size == input.witness.justice.size &&
    (input.model.justice.zip input.witness.justice).all fun (m, w) => m.size == w.size

theorem sameLiveness_spec {input : Input} (h : input.sameLiveness = true) :
    input.witness.fairness.size = input.model.fairness.size ∧
      input.model.justice.size = input.witness.justice.size ∧
      ∀ p ∈ input.model.justice.toList.zip input.witness.justice.toList, p.2.size = p.1.size := by
  simp only [sameLiveness, Bool.and_eq_true, beq_iff_eq, Array.all_eq_true_iff_forall_mem] at h
  obtain ⟨⟨fair, justice⟩, rows⟩ := h
  refine ⟨fair.symm, justice, fun p hp => ?_⟩
  have := rows p (by rw [← Array.mem_toList_iff, Array.toList_zip]; exact hp)
  simpa using this.symm

/-- Shared model literals are variables of the model, intervention targets variables of the
witness, and the other literals of the metadata in range. -/
def metadataInRange (input : Input) : Bool :=
  (input.selectedShared.all fun mp =>
    0 < mp.model / 2 && mp.model / 2 ≤ input.model.maxVar &&
      mp.witness / 2 ≤ input.witness.maxVar) &&
  input.selectedInterventions.all fun iv =>
    0 < iv.target / 2 && iv.target / 2 ≤ input.witness.maxVar &&
      iv.source / 2 ≤ input.witness.maxVar

/-- The shared witness literals are of distinct inputs and latches, and every witness latch resets
to `0`, `1`, or itself. -/
def eligible (input : Input) : Bool :=
  let base := input.witness.inputs.size + input.witness.latches.size
  let sources := input.selectedShared.map (·.witness / 2)
  (sources.all fun v => 0 < v && v ≤ base) && distinct sources (base + 1) &&
    input.witness.latches.all fun l => l.reset ≤ 1 || l.reset == l.current

theorem eligible_spec {input : Input} (h : input.eligible = true) :
    (∀ mp ∈ input.selectedShared, 0 < mp.witness / 2 ∧
      mp.witness / 2 ≤ input.witness.inputs.size + input.witness.latches.size) ∧
    (input.selectedShared.toList.map (·.witness / 2)).Nodup ∧
    ∀ l ∈ input.witness.latches, l.reset = 0 ∨ l.reset = 1 ∨ l.reset = l.current := by
  simp only [eligible, Bool.and_eq_true, Array.all_eq_true_iff_forall_mem] at h
  obtain ⟨⟨base, nodup⟩, resets⟩ := h
  refine ⟨fun mp hmp => by simpa using base _ (Array.mem_map_of_mem hmp),
    by simpa using distinct_spec nodup, fun l hl => ?_⟩
  have := resets l hl
  simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at this
  unfold Lit at *
  omega

/-- Every check that `validate` makes, with its message. -/
def checks (input : Input) : List (Bool × String) := [
  (input.model.binary, "the model is not in binary AIGER order"),
  (input.witness.binary, "the witness is not in binary AIGER order"),
  (input.model.inRange, "a model literal is out of range"),
  (input.witness.inRange, "a witness literal is out of range"),
  (input.sameLiveness, "model and witness differ in their fairness or justice properties"),
  (input.metadataInRange, "a shared mapping or intervention is out of range"),
  (distinct (input.selectedShared.map (·.model / 2)) (input.model.maxVar + 1),
    "a model variable is shared twice"),
  (input.witness.resetsStratified, "the witness resets are not stratified")]

/-- Accept an input for which the obligations are built, or report the first failed check. -/
def validate (input : Input) : Except String Unit :=
  match input.checks.find? (!·.1) with
  | some (_, message) => throw message
  | none => pure ()

theorem validate_spec {input : Input} (h : input.validate = .ok ()) :
    input.model.Binary ∧ input.witness.Binary ∧ input.sameLiveness = true := by
  unfold validate at h
  split at h
  next => cases h
  next none =>
    have all := List.find?_eq_none.mp none
    simp [checks] at all
    obtain ⟨model, witness, -, -, live, -⟩ := all
    exact ⟨Circuit.binary_spec model, Circuit.binary_spec witness, live⟩

end Input

/-- A checker input without its model, packed like `Aiger.PackedCircuit`, as `mc_hammer` writes it
into terms. -/
structure PackedInput where
  witness : Aiger.PackedCircuit
  width : Nat
  shared : Option Aiger.Packed
  interventions : Option Aiger.Packed

namespace PackedInput

/-- The input of `model` with the witness and metadata that `p` packs. -/
def decode (model : Aiger.Circuit) (p : PackedInput) : Input where
  model
  witness := p.witness.decode
  shared := p.shared.map fun packed => ⟨packed.toList (2 * p.width) fun entry =>
    { witness := Aiger.field0 p.width entry, model := Aiger.fieldsFrom1 p.width entry }⟩
  interventions := p.interventions.map fun packed => ⟨packed.toList (2 * p.width) fun entry =>
    { source := Aiger.field0 p.width entry, target := Aiger.fieldsFrom1 p.width entry }⟩

/-- A packed form of `input`. Untrusted: the checks run on what it decodes to. -/
def ofInput (input : Input) : PackedInput :=
  let shared := input.shared.getD #[]
  let interventions := input.interventions.getD #[]
  let width := Aiger.bitWidth <|
    shared.flatMap (fun entry => #[entry.witness, entry.model]) ++
      interventions.flatMap (fun entry => #[entry.source, entry.target])
  let pack (entries : Array (Nat × Nat)) :=
    Aiger.Packed.encode (2 * width) (entries.map fun (a, b) => Aiger.packPair width a b)
  { witness := .ofCircuit input.witness, width
    shared := input.shared.map fun entries =>
      pack (entries.map fun entry => (entry.witness, entry.model))
    interventions := input.interventions.map fun entries =>
      pack (entries.map fun entry => (entry.source, entry.target)) }

end PackedInput

end Obligations
end MCHammer
