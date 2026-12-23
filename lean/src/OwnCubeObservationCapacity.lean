import OwnCubeObservationThreshold

/-! Demand and available disjoint answers on the same page.
A strict extra answer requires an actual gap between these two
tests. All sets of rows here are finite native inputs. -/
namespace CoastlineQ.Own.Cube.Observation
open Complexity Complexity.TM
open KnotRoundTrip.Next Feedback.Native
open FinalWeave.Cube
open Port PNP.Replay Bundle Context Plate
open Weave.OddCube (Corner)
open scoped Classical
noncomputable section

variable {p z c : W} {B T U V : Finset W} {k : ℕ}

def All (p : W) (B : Finset W) (k : ℕ) :=
  ∀ U⊆Checks p, U.card≤k → fits p (B∪U)

def Pack (p : W) (B : Finset W) (n : ℕ) :=
  ∃ g : Fin n → W, (∀ i, g i∈cover p B) ∧
    ∀ i j, i≠j → Disjoint (misses p (g i)) (misses p (g j))

def Gap (p : W) (B : Finset W) (k : ℕ) :=
  All p B k ∧ ¬ Pack p B (k+1)

theorem all_iff (typed : B⊆Checks p) :
    All p B k ↔ ∀ T, Core p T → k<(T \ B).card := by
  constructor
  · intro all K core
    by_contra! small
    have inc : K \ B ⊆ Checks p := fun _ m =>
      checks.mpr (core.typed _ (Finset.mem_sdiff.mp m).1)
    obtain ⟨c,h⟩ := all _ inc small
    have sub : K⊆B∪(K \ B) := by
      intro r m
      by_cases present : r∈B
      · exact Finset.mem_union_left _ present
      exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨m,present⟩)
    exact core.whole ⟨c,covers.mp (restriction sub (covers.mpr h))⟩
  intro lower U inc cap
  by_contra none
  obtain ⟨K,sub,core⟩ := inside_core
    (fun _ m => checks.mp (Finset.union_subset typed inc m)) none
  have small : K \ B ⊆ U := by
    intro z m
    obtain ⟨a,out⟩ := Finset.mem_sdiff.mp m
    exact (Finset.mem_union.mp (sub a)).resolve_left out
  exact (lower _ core).not_ge ((Finset.card_le_card small).trans cap)

theorem pack_iff (core : Core p T) :
    Pack p B (k+1) ↔ ∃ g : Fin (k+1) → W, Book p B k g := by
  exact exists_congr fun _ => (equality core (Fintype.card_fin _)).symm

theorem affordable (core : Core p T) (h : Pack p B (k+1)) : All p B k := by
  obtain ⟨g,book⟩ := (pack_iff core).mp h
  intro V inc cap
  obtain ⟨i,good⟩ := book _ inc cap
  exact ⟨g i,covers.mp good⟩

theorem gap_iff (core : Core p T) :
    Gap p B k ↔ All p B k ∧
      ∀ (I : Type) [Fintype I] (g : I → W), Book p B k g → k+2≤Fintype.card I := by
  constructor
  · rintro ⟨legal,no⟩
    refine ⟨legal,?_⟩
    intro I _ g book
    have le := book.bound core
    by_contra! small
    have e : Fintype.card I=k+1 := by omega
    let a := Fintype.equivFinOfCardEq e
    apply no
    apply (pack_iff core).mpr
    refine ⟨g ∘ a.symm,fun U h low => ?_⟩
    obtain ⟨i,ok⟩ := book U h low
    exact ⟨a i,by simpa using ok⟩
  rintro ⟨legal,extra⟩
  refine ⟨legal,fun yes => ?_⟩
  obtain ⟨g,book⟩ := (pack_iff core).mp yes
  have false' := extra _ _ book
  rw [Fintype.card_fin] at false'
  omega

theorem none_at_zero (h : All p B 0) : Pack p B 1 := by
  obtain ⟨c,ok⟩ := h ∅ (Finset.empty_subset _) le_rfl
  rw [Finset.union_empty] at ok
  exact ⟨fun _ => c,fun _ => covers.mpr ok,fun i j ne => (ne (Subsingleton.elim i j)).elim⟩

theorem no_zero : ¬Gap p B 0 := fun h => h.2 (none_at_zero h.1)

theorem first_depth (small : Shortest p T) (fixed : B⊆forcedSet p) :
    All p B k ↔ B.card+k<T.card := by
  have inc : B⊆T := fixed.trans (all_cores small.1)
  rw [all_iff (show B⊆Checks p from fun _ m => checks.mpr (small.1.typed _ (inc m)))]
  constructor
  · intro least
    have high := least _ small.1
    have eq := Finset.card_sdiff_add_card_eq_card inc
    omega
  intro bound K core
  have a := small.2 _ core
  have eq := Finset.card_sdiff_add_card_eq_card (fixed.trans (all_cores core))
  omega

end
end CoastlineQ.Own.Cube.Observation
#print axioms CoastlineQ.Own.Cube.Observation.all_iff
#print axioms CoastlineQ.Own.Cube.Observation.gap_iff
#print axioms CoastlineQ.Own.Cube.Observation.first_depth
