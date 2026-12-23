import WalshCube
import Mathlib.Algebra.Algebra.Pi
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# A cross-rank bound for joint Walsh readout

Each observation has one common span of fiber indicators across all indices `u`.
The decoder may depend on `u`, but the two bases used for its expansion do not.
-/

namespace CrossRank
open GateSelf WalshCube
open scoped Classical Pointwise

noncomputable section

variable {r : ℕ} {Y Z : Type*}

/-- The fiber indicator indexed by a character and an observation value. -/
def row (S : Vec r → Vec r → Y) (key : Vec r × Y) (v : Vec r) : ℚ :=
  if S key.1 v = key.2 then 1 else 0

/-- Span over all indices, not a separate span for each index. -/
def fiberSpan (S : Vec r → Vec r → Y) : Submodule ℚ (Vec r → ℚ) :=
  Submodule.span ℚ (Set.range (row S))

private theorem row_mem (S : Vec r → Vec r → Y) (u : Vec r) (y : Y) :
    row S (u, y) ∈ fiberSpan S :=
  Submodule.subset_span ⟨(u, y), rfl⟩

/-- Orthogonality expresses every coordinate vector as a scaled sum of characters. -/
theorem eq_top_of_chi (P : Submodule ℚ (Vec r → ℚ)) (h : ∀ u, chi u ∈ P) : P = ⊤ := by
  rw [eq_top_iff, ← (Pi.basisFun ℚ (Vec r)).span_eq, Submodule.span_le, Set.range_subset_iff]
  intro w
  have hn : (Fintype.card (Vec r) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have expand : (Fintype.card (Vec r) : ℚ) • Pi.basisFun ℚ (Vec r) w =
      ∑ u : Vec r, chi u w • chi u := by
    funext v
    simp only [Pi.basisFun_apply, Pi.single_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_apply, WalshCube.orth, mul_ite, mul_one, mul_zero, eq_comm]
  apply (P.smul_mem_iff hn).mp
  rw [expand]
  exact P.sum_mem fun u _ => P.smul_mem _ (h u)

private theorem basis_rows (A : Submodule ℚ (Vec r → ℚ)) :
    ∃ a : Fin (Module.finrank ℚ A) → Vec r → ℚ, Submodule.span ℚ (Set.range a) = A := by
  let b := Module.finBasis ℚ A
  refine ⟨A.subtype ∘ b, ?_⟩
  rw [Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top,
    Submodule.range_subtype]

/-- The products of the two bases give a single dictionary indexed by `Fin a × Fin b`. -/
theorem card_le_of_product (A B : Submodule ℚ (Vec r → ℚ)) (h : ∀ u, chi u ∈ A * B) :
    Fintype.card (Vec r) ≤ Module.finrank ℚ A * Module.finrank ℚ B := by
  have full := eq_top_of_chi (A * B) h
  obtain ⟨a, ha⟩ := basis_rows A
  obtain ⟨b, hb⟩ := basis_rows B
  rw [← ha, ← hb, Submodule.span_mul_span, ← Set.image2_mul, Set.image2_range] at full
  simpa only [Module.finrank_pi, Fintype.card_prod, Fintype.card_fin] using
    finrank_le_of_span_eq_top full

/-- Each table entry multiplies the indicators of the corresponding two fibers.
Only signatures actually reached by this board need be summed over. -/
theorem readout_mem (S : Vec r → Vec r → Y) (t : Vec r → Vec r → Z)
    (u : Vec r) (d : Y → Z → ℚ) :
    (fun v => d (S u v) (t u v)) ∈ fiberSpan S * fiberSpan t := by
  have expand : (fun v => d (S u v) (t u v)) =
      ∑ y ∈ Finset.univ.image (S u), ∑ z ∈ Finset.univ.image (t u), d y z • (row S (u, y) * row t (u, z)) := by
    funext v
    have hS := Finset.mem_image_of_mem (S u) (Finset.mem_univ v)
    have ht := Finset.mem_image_of_mem (t u) (Finset.mem_univ v)
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, row,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, hS, ht, ite_true]
  rw [expand]
  refine Submodule.sum_mem _ fun y _ => Submodule.sum_mem _ fun z _ => ?_
  exact Submodule.smul_mem _ _ (Submodule.mul_mem_mul (row_mem S u y) (row_mem t u z))

/-- Only nonzero indices need a decoder. The constant table handles the zero character. -/
theorem card_le_of_readout (S : Vec r → Vec r → Y) (t : Vec r → Vec r → Z)
    (read : ∀ u, u ≠ 0 → ∃ d : Y → Z → ℚ, ∀ v, chi u v = d (S u v) (t u v)) :
    Fintype.card (Vec r) ≤ Module.finrank ℚ (fiberSpan S) * Module.finrank ℚ (fiberSpan t) := by
  apply card_le_of_product
  intro u
  obtain ⟨d, hd⟩ : ∃ d : Y → Z → ℚ, ∀ v, chi u v = d (S u v) (t u v) := by
    by_cases hu : u = 0
    · subst u
      exact ⟨fun _ _ => 1, WalshCube.zero_char⟩
    · exact read u hu
  rw [funext hd]
  exact readout_mem S t u d

/-- If each true character is constant on its joint fibers, the product of the two
indicator-span dimensions is at least the size of the cube. -/
theorem card_le_of_fibers (S : Vec r → Vec r → Y) (t : Vec r → Vec r → Z)
    (h : ∀ u, u ≠ 0 → ∀ v w, S u v = S u w → t u v = t u w → chi u v = chi u w) :
    Fintype.card (Vec r) ≤ Module.finrank ℚ (fiberSpan S) * Module.finrank ℚ (fiberSpan t) := by
  apply card_le_of_readout S t
  intro u hu
  refine ⟨fun y z => if p : ∃ w, S u w = y ∧ t u w = z then chi u p.choose else 0, ?_⟩
  intro v
  have hv : ∃ w, S u w = S u v ∧ t u w = t u v := ⟨v, rfl, rfl⟩
  simp only [dite_eq_left hv]
  exact (h u hu _ _ hv.choose_spec.1 hv.choose_spec.2).symm

end
end CrossRank
