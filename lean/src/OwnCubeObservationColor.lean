import OwnCubeObservationPeel

/-! Polychromatic coloring of the residual family of all minimal
obstructions is equivalent to a common supply of k+1 optimal
responses. A different coloring of each member gives just All. -/
namespace CoastlineQ.Own.Cube.Observation
open Complexity Complexity.TM
open KnotRoundTrip.Next Feedback.Native
open FinalWeave.Cube
open Port PNP.Replay Bundle Context Plate
open Weave.OddCube (Corner)
open scoped Classical
noncomputable section

variable {p : W} {B K : Finset W} {k : ℕ}

def Colors (p : W) (B : Finset W) (k : ℕ) (f : W → Fin (k+1)) :=
  ∀ T, Core p T → ∀ i, ∃ r∈T \ B, f r=i

theorem coloring (valid : p∈Shore.dom) :
    Pack p B (k+1) ↔ ∃ f, Colors p B k f := by
  constructor
  · rintro ⟨g,yes,dis⟩
    have unique (z : W) : ∃ i, ∀ j, z∈misses p (g j) → i=j := by
      by_cases present : ∃ j, z∈misses p (g j)
      · obtain ⟨i,old⟩ := present
        exact ⟨i,fun j m => Classical.byContradiction fun ne =>
          Finset.disjoint_left.mp (dis i j ne) old m⟩
      exact ⟨0,fun j m => (present ⟨j,m⟩).elim⟩
    choose f matchAt using unique
    refine ⟨f,fun T core i => ?_⟩
    obtain ⟨r,m,bad⟩ := excludes core (yes i).1
    exact ⟨r,Finset.mem_sdiff.mpr ⟨m,fun h => (missed.mp bad).2 ((yes i).2 r h)⟩,
      matchAt r i bad⟩
  rintro ⟨f,all⟩
  let D (i : Fin (k+1)) := (Checks p \ B).filter (fun r => f r=i)
  have hit (i) : Plate.Hits p (D i) := by
    intro T core
    obtain ⟨r,m,eq⟩ := all T core i
    obtain ⟨inT,out⟩ := Finset.mem_sdiff.mp m
    exact ⟨r,inT,Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr
      ⟨checks.mpr (core.typed _ inT),out⟩,eq⟩⟩
  choose g coverAll using fun i => (Plate.hits valid).mp (hit i)
  have color (i) (r) (bad : r∈misses p (g i)) : f r=i := by
    have m : r∈D i := Classical.byContradiction fun no =>
      (missed.mp bad).2 ((coverAll i).2 r no)
    exact (Finset.mem_filter.mp m).2
  refine ⟨g,fun i => ⟨(coverAll i).1,fun r m => (coverAll i).2 r ?_⟩,
    fun i j ne => Finset.disjoint_left.mpr fun r a b =>
      ne ((color i r a).symm.trans (color j r b))⟩
  exact fun h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).2 m

theorem local_color :
    k<K.card ↔ ∃ f : W → Fin (k+1), ∀ i, ∃ r∈K, f r=i := by
  constructor
  · intro bound
    have room : Fintype.card (Fin (k+1))≤Fintype.card ↥K := by
      rw [Fintype.card_fin,Fintype.card_coe];exact bound
    obtain ⟨chooseRow⟩ := Function.Embedding.nonempty_of_card_le room
    let w : Fin (k+1) → W := fun i => (chooseRow i).val
    have inj : Function.Injective w := fun _ _ same => chooseRow.injective (Subtype.ext same)
    exact ⟨Function.invFun w,fun i => ⟨w i,(chooseRow i).property,
      Function.leftInverse_invFun inj i⟩⟩
  rintro ⟨f,all⟩
  have size := Finset.card_le_card (show Finset.univ ⊆ K.image f from
    fun i _ => Finset.mem_image.mpr (all i))
  have le := size.trans Finset.card_image_le
  rw [Finset.card_univ,Fintype.card_fin] at le
  exact le

theorem interchange (valid : p∈Shore.dom) (typed : B⊆Checks p) :
    Gap p B k ↔
      (∀ T, Core p T → ∃ f : W → Fin (k+1), ∀ i, ∃ r∈T \ B, f r=i) ∧
      (¬∃ f : W → Fin (k+1), ∀ T, Core p T → ∀ i, ∃ r∈T \ B, f r=i) := by
  simp only [Gap,all_iff typed,coloring valid,Colors,local_color]

theorem palette (valid : p∈Shore.dom) (typed : B⊆Checks p) (core : Core p K) :
    ((∀ T, Core p T → k<(T \ B).card) ∧ ¬∃ f, Colors p B k f) ↔
      All p B k ∧ ∀ (I : Type) [Fintype I] (g : I → W),
        Book p B k g → k+2≤Fintype.card I := by
  rw [←gap_iff core,Gap,all_iff typed,coloring valid]

end
end CoastlineQ.Own.Cube.Observation
#print axioms CoastlineQ.Own.Cube.Observation.coloring
#print axioms CoastlineQ.Own.Cube.Observation.local_color
#print axioms CoastlineQ.Own.Cube.Observation.interchange
#print axioms CoastlineQ.Own.Cube.Observation.palette
