import FWShoreTransport

/-! Six is a bound on the number of source words needed by one
    consequence. The original KEEP still tests all its premises. -/
namespace FinalWeave.ShoreGuard
open Complexity Complexity.TM
open KnotRoundTrip.Next Coast.Native
open CoastlineQ CoastlineQ.Own Quant NativeJoin
open Backward (view see)
open ShoreFeature (label)
open scoped Classical
noncomputable section

private theorem reps (P : Packet) (e : Features) (U : Set Bits) (Q : Finset Bits) :
    ∃ D : Finset Bits, D.card ≤ Q.card ∧
      (∀ x∈D, x∈U ∧ x.length=width P.w) ∧
      ∀ z∈Q, z∈expand P e U → z∈expand P e (↑D : Set Bits) := by
  let T := Q.filter (fun z => z∈expand P e U)
  have source (z : ↥T) : ∃ x∈U, x.length=width P.w ∧ label e x=label e z.val :=
    (Finset.mem_filter.mp z.property).2
  choose f hf using source
  refine ⟨T.attach.image f,?_,?_,?_⟩
  · apply le_trans Finset.card_image_le
    rw [Finset.card_attach]
    exact Finset.card_filter_le .. 
  · intro x hx
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hx
    exact ⟨(hf z).1,(hf z).2.1⟩
  intro z hz active
  let u : ↥T := ⟨z,Finset.mem_filter.mpr ⟨hz,active⟩⟩
  exact ⟨f u, Finset.mem_image_of_mem f (Finset.mem_attach _ u),(hf u).2⟩

theorem six (P : Packet) (e : Features) (U : Set Bits) {z : Bits}
    (h : z ∈ FullStep P (expand P e U)) :
    ∃ D : Finset Bits, D.card ≤ 6 ∧ (∀ x∈D, x∈U ∧ x.length=width P.w) ∧
      z ∈ FullStep P (expand P e (↑D : Set Bits)) := by
  change Generated P (expand P e U) z at h
  cases h with
  | seed r a ok dec dist =>
    exact ⟨∅,by simp,by simp,Generated.seed r a ok dec dist⟩
  | step r t m a v ok dec active old =>
    let get : ↥(omittedPairs 2) → Bits := fun O =>
      let s := keepSelector O.val O.property
      query P.D P.w t m (fun i => extendAddr m a (s i)) (fun i => v (s i))
    obtain ⟨D,small,valid,retain⟩ := reps P e U ((omittedPairs 2).attach.image get)
    refine ⟨D,?_,valid,Generated.step r t m a v ok dec active ?_⟩
    · apply small.trans
      apply le_trans Finset.card_image_le
      rw [Finset.card_attach,omittedPairs_count]
      decide
    rw [prior,testAllKeep_iff] at old ⊢
    intro O hi
    have u := old O hi
    dsimp only at u ⊢
    split
    · rename_i dist
      rw [ite_eq_left dist] at u
      exact (see P _ _ _ _ _).mpr (retain (get ⟨O,hi⟩)
        (Finset.mem_image_of_mem _ (Finset.mem_attach _ _)) ((see P _ _ _ _ _).mp u))
    rfl

end
end FinalWeave.ShoreGuard
#print axioms FinalWeave.ShoreGuard.six
