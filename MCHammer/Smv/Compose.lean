module

public import MCHammer.Smv.Simplify

@[expose] public section

/-!
# Single specifications

A specification holds exactly when the program with only that specification is correct
(`satisfies_iff_only`).
-/

namespace MCHammer
namespace Smv

namespace Program

variable (P : Program)

/-- The program with every specification except `s` removed. -/
def only : Spec → Program
  | .invar i => { P with invarSpecs := P.invarSpecs[i]?.toList, ltlSpecs := [] }
  | .ltl i => { P with invarSpecs := [], ltlSpecs := P.ltlSpecs[i]?.toList }

/-- Every specification of the program. -/
def specs : List Spec :=
  (List.range P.invarSpecs.length).map .invar ++ (List.range P.ltlSpecs.length).map .ltl

/-- A specification holds exactly when the program restricted to it is correct. -/
theorem satisfies_iff_only : ∀ s, P.Satisfies s ↔ (P.only s).Correct
  | .invar i =>
    ⟨fun h => ⟨fun p m => h p (by simpa [only] using m), fun _ m => by simp [only] at m⟩,
      fun h p m => h.1 p (by simpa [only] using m)⟩
  | .ltl i =>
    ⟨fun h => ⟨fun _ m => by simp [only] at m, fun φ m => h φ (by simpa [only] using m)⟩,
      fun h φ m => h.2 φ (by simpa [only] using m)⟩

theorem satisfies_of_correct_only {s : Spec} (h : (P.only s).Correct) : P.Satisfies s :=
  (P.satisfies_iff_only s).mpr h

end Program
end Smv
end MCHammer
