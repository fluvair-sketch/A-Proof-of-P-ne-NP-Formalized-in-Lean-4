import ReverseSignature

/-! A concrete counterexample to surjectivity, using no extra input field. -/
namespace SolverImage
open Complexity.SAT
open PNP.PrefixLanguage (Word Live)
open PNP.Transfer (Reader Correct)

def blank : Word := CNF.encode []

theorem one_bit (b : Bool) : ThreeSAT.Witness blank [b] := by
  refine ⟨⟨[],rfl,by simp,by simp⟩,?_⟩
  apply (ThreeSAT.Syntax.encode_mem_language_iff []).mpr
  intro c h
  cases h

theorem at_tip (b : Bool) : Back blank [b] [b] := by
  have w := one_bit b
  obtain ⟨h0,h1⟩ := (no_children_iff w).mpr rfl
  exact .stop w h0 h1

/-- At depth one the two distinct live prefixes are mapped to two distinct
witnesses. At depth zero only false survives. The other witness is legal. -/
theorem example_drop :
    (∀ b : Bool, [b] ∈ image blank 1) ∧ [false] ∈ image blank 0 ∧
    ThreeSAT.Witness blank [true] ∧ [true] ∉ image blank 0 := by
  refine ⟨fun b => ⟨[b],rfl,at_tip b⟩,⟨[],rfl,.zero (at_tip false)⟩,one_bit true,?_⟩
  intro kept
  exact (survives (p:=[]) (at_tip true)).mp kept (at_tip false).live

/-- Depth must be fixed: one formula alone does not give a bare injection
from prefixes of *different* lengths. -/
theorem different_depths {r : Reader} (hr : Correct r) :
    pick r blank [] = pick r blank [false] ∧ ([] : Word) ≠ [false] := by
  have a := ((back_iff hr blank [false] []).mp (.zero (at_tip false))).2
  have b := ((back_iff hr blank [false] [false]).mp (at_tip false)).2
  exact ⟨a.trans b.symm,by decide⟩
end SolverImage
