import OwnCubeObservationCapacity

/-! Deleting one available response and making one more test
permanent. If every solution of the augmented problem has a
failure set disjoint from the deleted response, feasibility and
the optimal response count both move by exactly one. -/
namespace CoastlineQ.Own.Cube.Observation
open Complexity Complexity.TM
open KnotRoundTrip.Next Feedback.Native
open FinalWeave.Cube
open Port PNP.Replay Bundle Context Plate
open Weave.OddCube (Corner)
open scoped Classical
noncomputable section

variable {p z c : W} {B T : Finset W} {k : ℕ}

structure Step (p : W) (B : Finset W) (z c : W) : Prop where
  width : z∈Checks p
  base : c∈cover p B
  separate : ∀ d∈cover p (insert z B), Disjoint (misses p c) (misses p d)

theorem Step.all (s : Step p B z c) (k : ℕ) :
    All p B (k+1) ↔ All p (insert z B) k := by
  constructor
  · intro source U typed low
    have ok := source (insert z U) (Finset.insert_subset s.width typed)
      ((Finset.card_insert_le z U).trans (Nat.succ_le_succ low))
    simpa only [Finset.union_insert,Finset.insert_union] using ok
  intro target U typed low
  by_cases ready : ∀ r∈U, demand p c r
  · exact ⟨c,covers.mp ⟨s.base.1,fun r m => (Finset.mem_union.mp m).elim
      (s.base.2 r) (ready r)⟩⟩
  push Not at ready
  obtain ⟨r,m,no⟩ := ready
  have w := checks.mp (typed m)
  have small : (U.erase r).card≤k := by
    have size := Finset.card_erase_add_one m
    omega
  obtain ⟨d,fit⟩ := target _ ((Finset.erase_subset r U).trans typed) small
  have parts := covers.mpr fit
  have plus : d∈cover p (insert z B) := restriction Finset.subset_union_left parts
  have yes : demand p d r := Classical.byContradiction fun bad =>
    Finset.disjoint_left.mp (s.separate d plus) (missed.mpr ⟨w,no⟩) (missed.mpr ⟨w,bad⟩)
  refine ⟨d,covers.mp ⟨parts.1,fun u h => ?_⟩⟩
  rcases Finset.mem_union.mp h with old|more
  · exact plus.2 _ (Finset.mem_insert_of_mem old)
  by_cases eq : u=r
  · exact eq.symm ▸ yes
  exact parts.2 _ (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨eq,more⟩))

theorem discard (width : z∈Checks p) (h : Pack p B (k+1)) : Pack p (insert z B) k := by
  obtain ⟨g,each,pairs⟩ := h
  have drop : ∃ j : Fin (k+1), ∀ i, i≠j → demand p (g i) z := by
    by_cases fail : ∃ j, ¬demand p (g j) z
    · obtain ⟨j,no⟩ := fail
      exact ⟨j,fun i ne => Classical.byContradiction fun bad =>
        Finset.disjoint_left.mp (pairs i j ne) (missed.mpr ⟨checks.mp width,bad⟩)
          (missed.mpr ⟨checks.mp width,no⟩)⟩
    exact ⟨0,fun i _ => Classical.byContradiction fun bad => fail ⟨i,bad⟩⟩
  obtain ⟨j,ok⟩ := drop
  refine ⟨fun i => g (j.succAbove i),fun i => ⟨(each _).1,fun r m => ?_⟩,
    fun i l ne => pairs _ _ (fun e => ne (Fin.succAbove_right_injective e))⟩
  rcases Finset.mem_insert.mp m with rfl|old
  · exact ok _ (Fin.succAbove_ne _ _)
  exact (each _).2 r old

theorem Step.pack (s : Step p B z c) (k : ℕ) :
    Pack p B (k+1) ↔ Pack p (insert z B) k := by
  refine ⟨discard s.width,?_⟩
  rintro ⟨g,each,pairs⟩
  let seq : Fin (k+1) → W := Fin.cons c g
  have first : seq 0=c := rfl
  have next (i) : seq (Fin.succ i)=g i := by simp [seq]
  refine ⟨seq,?_,?_⟩
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [first];exact s.base
    rw [next];exact restriction (Finset.subset_insert _ _) (each j)
  intro i j
  refine Fin.cases ?_ (fun a => ?_) i
  · refine Fin.cases ?_ (fun b => ?_) j
    · exact fun ne => (ne rfl).elim
    rw [first,next];exact fun _ => s.separate _ (each b)
  refine Fin.cases ?_ (fun b => ?_) j
  · rw [next,first];exact fun _ => (s.separate _ (each a)).symm
  rw [next,next]
  exact fun ne => pairs _ _ (fun eq => ne (congrArg Fin.succ eq))

theorem Step.gap (s : Step p B z c) (k : ℕ) :
    Gap p B (k+1) ↔ Gap p (insert z B) k := by
  rw [Gap,Gap,s.all,s.pack]

theorem of_fault (typed : B⊆Checks p) (old : z∉B) (f : Fault p c z) :
    Step p B z c := by
  have charge : c∈cover p B := by
    rw [clear_rows typed f.1,solo f]
    exact Finset.disjoint_left.mpr fun _ a b => old ((Finset.mem_singleton.mp a) ▸ b)
  refine ⟨checks.mpr f.2.1,charge,fun d ok => ?_⟩
  rw [solo f]
  refine Finset.disjoint_left.mpr fun r a b => ?_
  rw [Finset.mem_singleton] at a
  exact (missed.mp b).2 (ok.2 _ (Finset.mem_insert.mpr (.inl a)))

end
end CoastlineQ.Own.Cube.Observation
#print axioms CoastlineQ.Own.Cube.Observation.Step.all
#print axioms CoastlineQ.Own.Cube.Observation.Step.pack
#print axioms CoastlineQ.Own.Cube.Observation.Step.gap
#print axioms CoastlineQ.Own.Cube.Observation.of_fault
