import OwnCubeObservationBook

/-! The singleton mandatory failures and one non-singleton
semantic class yield a sharp output count for arbitrary native
tests. They all live on the same page. No extra bits on the
ordinary input of Q are postulated. -/
namespace CoastlineQ.Own.Cube.Observation
open Complexity Complexity.TM
open KnotRoundTrip.Next Feedback.Native
open FinalWeave.Cube
open Port PNP.Replay Bundle Context Plate
open Weave.OddCube (Corner)
open scoped Classical
noncomputable section

variable {p c z : W} {B T D : Finset W} {k : ℕ} {I : Type}

theorem class_code (valid : p∈Shore.dom) (tiny : Plate.Minimal p D) :
    ∃ c : W, c.length≤p.length^3 ∧ misses p c=D := by
  obtain ⟨c,fee,ok⟩ := (Plate.hits valid).mp tiny.1
  have sub : misses p c ⊆ D :=
    fun r m => Classical.byContradiction fun h => (missed.mp m).2 (ok r h)
  refine ⟨c,fee,Finset.Subset.antisymm sub ?_⟩
  exact Classical.byContradiction fun off =>
    tiny.2 _ ⟨sub,off⟩ (fun _ core => excludes core fee)

theorem solo (g : Fault p c z) : misses p c={z} := by
  ext r
  rw [missed,Finset.mem_singleton]
  exact ⟨fun h => (g.2.2 r h.1).mp h.2,fun e =>
    ⟨e.symm ▸ g.2.1, (g.2.2 _ (e.symm ▸ g.2.1)).mpr e⟩⟩

theorem clear_rows (typed : B⊆Checks p) (fee : c.length≤p.length^3) :
    c∈cover p B ↔ Disjoint (misses p c) B := by
  constructor
  · exact fun yes => Finset.disjoint_left.mpr fun z m u => (missed.mp m).2 (yes.2 z u)
  intro dis
  exact ⟨fee,fun _ m => Classical.byContradiction fun fail =>
    Finset.disjoint_left.mp dis (missed.mpr ⟨checks.mp (typed m),fail⟩) m⟩

def defects (p : W) (B D : Finset W) : Option ↥(forcedSet p \ B) → Finset W
  | none => D
  | some i => {i.val}

theorem disjoint_errors (off : Disjoint D (forcedSet p)) (B : Finset W) :
    ∀ i j, i≠j → Disjoint (defects p B D i) (defects p B D j) := by
  rintro (_|i) (_|j) ne
  · exact (ne rfl).elim
  · exact Finset.disjoint_left.mpr fun z m h =>
      Finset.disjoint_left.mp off m ((Finset.mem_singleton.mp h).symm ▸ (Finset.mem_sdiff.mp j.property).1)
  · exact Finset.disjoint_left.mpr fun z h m =>
      Finset.disjoint_left.mp off m ((Finset.mem_singleton.mp h).symm ▸ (Finset.mem_sdiff.mp i.property).1)
  exact Finset.disjoint_left.mpr fun _ a b =>
    ne (congrArg some (Subtype.ext ((Finset.mem_singleton.mp a).symm.trans (Finset.mem_singleton.mp b))))

theorem pack_codes (valid : p∈Shore.dom) (no : p∉Shore.Q) (typed : B⊆Checks p)
    (tiny : Plate.Minimal p D) (off : Disjoint D (forcedSet p)) (openD : Disjoint D B) :
    ∃ g : Option ↥(forcedSet p \ B) → W, (∀ i, g i∈cover p B) ∧
      (∀ i, misses p (g i)=defects p B D i) ∧ apart p B g := by
  obtain ⟨c,fee,defect⟩ := class_code valid tiny
  choose f fault using fun i : ↥(forcedSet p \ B) =>
    (mandatory_iff valid no).mp (member.mp (Finset.mem_sdiff.mp i.property).1)
  let g : Option ↥(forcedSet p \ B) → W := fun i => Option.elim i c f
  have eq (i) : misses p (g i)=defects p B D i := by
    cases i
    · exact defect
    exact solo (fault _)
  have each (i) : g i∈cover p B := by
    have price : (g i).length≤p.length^3 := by
      cases i
      · exact fee
      exact (fault _).1
    rw [clear_rows typed price,eq]
    cases i with
    | none => exact openD
    | some j =>
      exact Finset.disjoint_left.mpr fun _ a b =>
        (Finset.mem_sdiff.mp j.property).2 ((Finset.mem_singleton.mp a) ▸ b)
  refine ⟨g,each,eq,(disjoint_iff each).mpr (fun i j ne => ?_)⟩
  rw [eq,eq]
  exact disjoint_errors off B i j ne

theorem upper (valid : p∈Shore.dom) (no : p∉Shore.Q) (typed : B⊆Checks p)
    (tiny : Plate.Minimal p D) (off : Disjoint D (forcedSet p)) (openD : Disjoint D B)
    (size : k≤(forcedSet p \ B).card) :
    ∃ g : Fin (k+1) → W, Book p B k g := by
  obtain ⟨g,each,_,pairs⟩ := pack_codes valid no typed tiny off openD
  have le : Fintype.card (Fin (k+1)) ≤ Fintype.card (Option ↥(forcedSet p \ B)) := by
    simpa only [Fintype.card_fin,Fintype.card_option,Fintype.card_coe] using Nat.succ_le_succ size
  obtain ⟨i⟩ := Function.Embedding.nonempty_of_card_le le
  exact ⟨g ∘ i,apart_book (by simp) (fun j => each _) (fun z m a b l r =>
    i.injective (pairs z m _ _ l r))⟩

end
end CoastlineQ.Own.Cube.Observation
#print axioms CoastlineQ.Own.Cube.Observation.class_code
#print axioms CoastlineQ.Own.Cube.Observation.pack_codes
#print axioms CoastlineQ.Own.Cube.Observation.upper
