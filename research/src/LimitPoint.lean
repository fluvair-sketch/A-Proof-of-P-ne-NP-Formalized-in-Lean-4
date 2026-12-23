import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic.Choose

/-! # Common limits of refining finite observations

Only the space of observation sequences carries a topology. The source `X` is arbitrary.
-/

open Filter Topology

namespace LimitPoint

/-- The sequence of observations of `x`, with the product topology on `ℕ → ℕ`. -/
def display {X : Type} (f : ℕ → X → ℕ) (x : X) (i : ℕ) : ℕ := f i x

/-- Each coordinate of a point in the closure is realized by an element of `P`. -/
theorem recover {X : Type} (f : ℕ → X → ℕ) (P : Set X) {z : ℕ → ℕ}
    (hz : z ∈ closure (display f '' P)) (k : ℕ) : ∃ x ∈ P, f k x = z k := by
  have ev : Continuous (fun w : ℕ → ℕ => w k) := continuous_apply k
  have ho : IsOpen {w : ℕ → ℕ | w k = z k} :=
    (isOpen_discrete ({z k} : Set ℕ)).preimage ev
  obtain ⟨w, hw, x, hx, rfl⟩ := mem_closure_iff.mp hz _ ho rfl
  exact ⟨x, hx, hw⟩

/-- The two closures meet exactly when a pair can be matched at every level.
The witnesses may depend on the level. -/
theorem shared_iff {X : Type} (f : ℕ → X → ℕ)
    (fin : ∀ k, (Set.range (f k)).Finite)
    (refineLevel : ∀ k l, k ≤ l → ∀ x y, f l x = f l y → f k x = f k y)
    (P N : Set X) :
    (∃ z, z ∈ closure (display f '' P) ∧ z ∈ closure (display f '' N)) ↔
      ∀ k, ∃ x ∈ P, ∃ y ∈ N, f k x = f k y := by
  constructor
  · rintro ⟨z, hP, hN⟩ k
    obtain ⟨x, hx, ex⟩ := recover f P hP k
    obtain ⟨y, hy, ey⟩ := recover f N hN k
    exact ⟨x, hx, y, hy, ex.trans ey.symm⟩
  · intro h
    choose x hx y hy hxy using h
    obtain ⟨U, hU⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
    -- A single ultrafilter selects an eventual value in each finite range.
    have stable (k : ℕ) : ∃ a ∈ Set.range (f k), ∀ᶠ n in U, f k (x n) = a := by
      refine (Ultrafilter.eventually_exists_mem_iff (f := U)
        (P := fun a n => f k (x n) = a) (fin k)).mp ?_
      exact Eventually.of_forall fun n => ⟨f k (x n), ⟨x n, rfl⟩, rfl⟩
    choose z _ hz using stable
    have tx : Tendsto (fun n => display f (x n)) U (𝓝 z) := by
      apply tendsto_pi_nhds.mpr
      intro k
      exact tendsto_nhds_of_eventually_eq (hz k)
    -- For fixed k, the two observations agree as soon as n ≥ k.
    have ty : Tendsto (fun n => display f (y n)) U (𝓝 z) := by
      refine tendsto_pi_nhds.mpr fun k => (tx.apply_nhds k).congr' ?_
      exact ((eventually_ge_atTop k).filter_mono hU).mono fun n hkn =>
        refineLevel k n hkn (x n) (y n) (hxy n)
    refine ⟨z, mem_closure_of_tendsto tx ?_, mem_closure_of_tendsto ty ?_⟩
    · exact Eventually.of_forall fun n => ⟨x n, hx n, rfl⟩
    · exact Eventually.of_forall fun n => ⟨y n, hy n, rfl⟩

end LimitPoint
