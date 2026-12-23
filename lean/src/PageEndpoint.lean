import ResetBlocks

/-! # Summary of the page-switch reduction and its limits -/
namespace PageEndpoint
open PNP Book Observation RawWire QuotientWalk ZeroFiber LivePairs
open scoped Classical
noncomputable section

/-- These are equivalent targets. None of them is assumed true in the
unconditional part of the graph or in the finite-alphabet construction. -/
theorem targets :
    (ArithmeticTransfer.SourceTransfer ↔ ¬ Uniform) ∧
    (ArithmeticTransfer.SourceTransfer ↔ ∀ k, Odd machine (panel k)) ∧
    (ArithmeticTransfer.SourceTransfer ↔ ∀ k, Bridge.Crossing k) ∧
    (ArithmeticTransfer.SourceTransfer ↔ OrbitContact.Contact) ∧
    (ArithmeticTransfer.SourceTransfer ↔ blank ∈ closure (output '' OnePoint.pos) \ (output '' OnePoint.pos)) :=
  ⟨Bridge.raw_iff,Bridge.panel_iff,Bridge.two_junctions,OrbitContact.criterion,Center.fixed_point⟩

/-- Visible sheet labels are not a hidden switch. Any *one* true
trajectory that returns to the same tag has even length. -/
theorem price (k : ℕ) :
    (∀ b, ∃ f : Label × Windows.Scan → Bool, ∀ p, f (panel k (machine.J b p)) ≠ f (panel k p)) ∧
    (∀ x y w, Routes.Phys x w y → panel k x = panel k y → w.length%2=0) ∧
    ∀ z w, Walk machine (panel k) z w z → w.length%2=1 → k < 2*w.length := by
  refine ⟨fun b => Bridge.separate b k,?_,fun _ _ h e => Bridge.no_fixed_pattern h e⟩
  intro x y w p e
  by_contra bad
  exact Rigidity.no_one_break k p (by omega) e

/-- At the distinguished starts a two-step invariant bit need only separate
one pair in order to extract a genuine word on that input. -/
theorem search (q : Query) :
    (∀ z : Sensor, output q z = true → ∃ i < width q, Follow.Ext q (word q i)) ∧
    (yes q ↔ ∃ z : Sensor, output q z = true) := by
  refine ⟨fun _ h => Center.witness_sensor h,?_,?_⟩
  · intro y
    obtain ⟨z,unique⟩ := Atoms.atom y
    exact ⟨z,(unique q).mpr rfl⟩
  · rintro ⟨z,h⟩
    obtain ⟨i,_,g⟩ := Center.witness_sensor h
    exact ⟨word q i,g⟩

/-- The missing assertion is the premise, for ALL fixed public levels. -/
theorem conditional (h : ∀ k, Odd machine (panel k)) :
    ArithmeticTransfer.SourceTransfer ∧ Complexity.P ≠ Complexity.NP := by
  have src := Bridge.panel_iff.mpr h
  exact ⟨src,ArithmeticTransfer.separation_of_transfer src⟩
end
end PageEndpoint
