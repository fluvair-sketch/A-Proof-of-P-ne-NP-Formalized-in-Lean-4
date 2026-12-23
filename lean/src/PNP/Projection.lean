module

public import PNP.Observation
public import Complexitylib.Languages.Trivial

/-!
# Projecting ultrafilters onto polynomial-time tests

Two ultrafilters can agree on every language in `P` while giving opposite
answers on `L` exactly when `L` is outside `P`. Restricting `L` to `NP`
gives equivalent criteria for collapse and separation, not a proof of either.
-/

@[expose] public section

namespace PNP.Projection

/-- The closure laws needed to apply the general observation criterion to `P`. -/
theorem booleanClosed_P : PNP.Observation.BooleanClosed Complexity.P where
  empty_mem := Complexity.empty_mem_P
  compl_mem := Complexity.P_compl
  inter_mem := Complexity.P_inter

/-- A common boundary relative to all polynomial-time tests. -/
def Boundary (L : Complexity.Language) : Prop :=
  PNP.Observation.HasCommonBoundary Complexity.P L

/-- A language has a common boundary exactly when it is not in `P`. -/
theorem boundary_iff (L : Complexity.Language) : Boundary L ↔ L ∉ Complexity.P :=
  PNP.Observation.hasCommonBoundary_iff_notMem booleanClosed_P L

/-- No language in `NP` has a common boundary relative to `P`. -/
def NoNPBoundary : Prop := ∀ L ∈ Complexity.NP, ¬ Boundary L

/-- Under the no-boundary hypothesis, each `NP` language belongs to `P`. -/
theorem decide_of_no_boundary (h : NoNPBoundary) {L : Complexity.Language}
    (hL : L ∈ Complexity.NP) : L ∈ Complexity.P := by
  by_contra hn
  exact h L hL ((boundary_iff L).mpr hn)

/-- The converse inclusion uses the boundary criterion; `P ⊆ NP` is unconditional. -/
theorem collapse_iff : Complexity.P = Complexity.NP ↔ NoNPBoundary := by
  constructor
  · intro heq L hL hb
    apply (boundary_iff L).mp hb
    rwa [heq]
  · intro h
    apply Set.Subset.antisymm Complexity.P_subset_NP
    intro L hL
    exact decide_of_no_boundary h hL

/-- Retain just the polynomial-time tests to which an ultrafilter answers yes. -/
def project (u : Ultrafilter (List Bool)) : Set Complexity.P :=
  {T | T.val ∈ u}

/-- A boundary is witnessed by opposite answers in a single fiber of `project`. -/
theorem boundary_iff_sameProjection (L : Complexity.Language) :
    Boundary L ↔ ∃ u v : Ultrafilter (List Bool), project u = project v ∧ L ∈ u ∧ L ∉ v := by
  constructor
  · rintro ⟨u, v, hu, hv, huv⟩
    refine ⟨u, v, ?_, hu, Ultrafilter.compl_mem_iff_notMem.mp hv⟩
    exact Set.ext fun T => huv T.val T.property
  · rintro ⟨u, v, huv, hu, hv⟩
    refine ⟨u, v, hu, Ultrafilter.compl_mem_iff_notMem.mpr hv, ?_⟩
    intro T ht
    exact Set.ext_iff.mp huv ⟨T, ht⟩

/-- Separation is equivalent to an `NP` language distinguishing two representatives
of the same polynomial-time observation. -/
theorem separation_iff :
    Complexity.P ≠ Complexity.NP ↔
      ∃ L ∈ Complexity.NP, ∃ u v : Ultrafilter (List Bool),
        project u = project v ∧ L ∈ u ∧ L ∉ v := by
  constructor
  · intro h
    by_contra hn
    apply h
    apply collapse_iff.mpr
    intro L hL hb
    exact hn ⟨L, hL, (boundary_iff_sameProjection L).mp hb⟩
  · rintro ⟨L, hL, h⟩ heq
    exact collapse_iff.mp heq L hL ((boundary_iff_sameProjection L).mpr h)

end PNP.Projection
