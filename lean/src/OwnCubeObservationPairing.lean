import OwnCubeObservationExclusion

/-! Adversarial pairing of responses. A shared failed row can
eliminate two answers in one test. The remaining unpaired codes
give a genuine packing. All bounds count alternatives, not steps. -/
namespace CoastlineQ.Own.Cube.Observation
open Complexity Complexity.TM
open KnotRoundTrip.Next Feedback.Native
open FinalWeave.Cube
open Port PNP.Replay Bundle Context Plate
open Weave.OddCube (Corner)
open scoped Classical
noncomputable section

variable {p : W} {B T : Finset W} {k r n : ℕ} {I : Type} [Fintype I]
    {g : I → W}

theorem Pack.restrict (h : Pack p B n) (small : r≤n) : Pack p B r := by
  obtain ⟨f,base,pairwise⟩ := h
  let e : Fin r ↪ Fin n := Fin.castLEEmb small
  exact ⟨f ∘ e,fun i => base _,fun i j ne => pairwise _ _ (fun eq => ne (e.injective eq))⟩

theorem Book.reduce (book : Book p B (k+1) g) {z : W} (typed : z∈Checks p) {a b : I}
    (left : g a∉cover p (insert z B)) (right : g b∉cover p (insert z B)) :
    Book p B k (fun i : ↥(((Finset.univ : Finset I).erase a).erase b) => g i.val) := by
  intro U ok size
  obtain ⟨i,m⟩ := book (insert z U) (Finset.insert_subset typed ok)
    ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ size))
  rw [Finset.union_insert] at m
  have hits : g i∈cover p (insert z B) :=
    restriction (Finset.insert_subset_insert _ Finset.subset_union_left) m
  have notA : i≠a := fun same => left (same ▸ hits)
  have notB : i≠b := fun same => right (same ▸ hits)
  exact ⟨⟨i,Finset.mem_erase.mpr ⟨notB,Finset.mem_erase.mpr ⟨notA,Finset.mem_univ _⟩⟩⟩,
    restriction (Finset.subset_insert _ _) m⟩

theorem Book.pairing (core : Core p T) (book : Book p B k g) :
    ∃ s, Pack p B s ∧ 2*(k+1)≤Fintype.card I+s := by
  induction k generalizing I with
  | zero =>
    obtain ⟨i,yes⟩ := book ∅ (Finset.empty_subset _) le_rfl
    rw [Finset.union_empty] at yes
    have size := book.bound core
    exact ⟨1,⟨fun _ => g i,fun _ => yes,fun a b ne => (ne (Subsingleton.elim a b)).elim⟩,
      by omega⟩
  | succ k ih =>
    by_cases dis : apart p B g
    · obtain ⟨j,pass⟩ := book ∅ (Finset.empty_subset _) (Nat.zero_le _)
      rw [Finset.union_empty] at pass
      have base (i) : g i∈cover p B := by
        by_contra bad
        obtain ⟨z,w,fail⟩ := first_miss core B (g j)
        have same := dis z w i j (fun ok => bad (restriction (Finset.subset_insert _ _) ok)) fail
        exact bad (same.symm ▸ pass)
      have good := (disjoint_iff base).mp dis
      have size := book.bound core
      let e := (Fintype.equivFin I).symm
      exact ⟨Fintype.card I,⟨g ∘ e,fun i => base _,
        fun i j ne => good _ _ (fun eq => ne (e.injective eq))⟩,by omega⟩
    unfold apart at dis
    push Not at dis
    obtain ⟨z,w,a,b,x,y,ne⟩ := dis
    obtain ⟨s,real,bound⟩ := ih (book.reduce w x y)
    rw [Fintype.card_coe] at bound
    have size : (((Finset.univ : Finset I).erase a).erase b).card+2=Fintype.card I := by
      have first := Finset.card_erase_add_one (Finset.mem_univ a)
      have second := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨Ne.symm ne,Finset.mem_univ b⟩)
      rw [Finset.card_univ] at first
      omega
    exact ⟨s,real,by omega⟩

theorem Book.surcharge (core : Core p T) (book : Book p B k g) (few : ¬Pack p B (r+1)) :
    2*(k+1)≤Fintype.card I+r := by
  obtain ⟨s,pack,high⟩ := book.pairing core
  have cap : s≤r := le_of_not_gt fun gt => few (pack.restrict gt)
  omega

theorem Book.twice (core : Core p T) (book : Book p B k g) (few : ¬Pack p B 2) :
    2*k+1≤Fintype.card I := by
  have bound := book.surcharge (r:=1) core few
  omega

end
end CoastlineQ.Own.Cube.Observation
#print axioms CoastlineQ.Own.Cube.Observation.Book.reduce
#print axioms CoastlineQ.Own.Cube.Observation.Book.pairing
#print axioms CoastlineQ.Own.Cube.Observation.Book.surcharge
#print axioms CoastlineQ.Own.Cube.Observation.Book.twice
