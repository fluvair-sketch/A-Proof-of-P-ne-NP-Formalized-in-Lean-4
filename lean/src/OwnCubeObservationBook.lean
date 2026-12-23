import OwnCubeObservationPrefix

/-! How many fixed outputs suffice for all menus of up to k rows?
The charge is per output. A code is chosen after the menu is
known. There is no bound on how the reader obtains the index. -/
namespace CoastlineQ.Own.Cube.Observation
open Complexity Complexity.TM
open KnotRoundTrip.Next Feedback.Native
open FinalWeave.Cube
open Port PNP.Replay Bundle Context Plate
open Weave.OddCube (Corner)
open scoped Classical
noncomputable section

variable {p c z : W} {B T Z : Finset W} {k : ℕ} {I : Type} [Fintype I]
    {g : I → W}

def Book (p : W) (B : Finset W) (k : ℕ) (g : I → W) :=
  ∀ Z⊆Checks p, Z.card≤k → ∃ i, g i∈cover p (B∪Z)

def apart (p : W) (B : Finset W) (g : I → W) :=
  ∀ z∈Checks p, ∀ i j, (g i∉cover p (insert z B)) →
    (g j∉cover p (insert z B)) → i=j

theorem first_miss (core : Core p T) (B : Finset W) (c : W) :
    ∃ z∈Checks p, c∉cover p (insert z B) := by
  by_contra! every
  obtain ⟨r,m⟩ := core_nonempty core
  have ok (x) (a : x∈T) := every x (checks.mpr (core.typed x a))
  exact core.whole ⟨c,(ok r m).1,fun r mem =>
    (ok r (Finset.mem_toList.mp mem)).2 _ (Finset.mem_insert_self ..)⟩

theorem Book.image (book : Book p B k g) (r : I → W)
    (bad : ∀ i, r i∈Checks p ∧ g i∉cover p (insert (r i) B)) :
    k < (Finset.univ.image r).card := by
  by_contra! cap
  have sub : Finset.univ.image r ⊆ Checks p := by
    intro z m
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp m
    exact (bad i).1
  obtain ⟨i,ok⟩ := book _ sub cap
  exact (bad i).2 (restriction (Finset.insert_subset
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    Finset.subset_union_left) ok)

theorem Book.bound (book : Book p B k g) (core : Core p T) :
    k < Fintype.card I := by
  choose r bad using fun i => first_miss core B (g i)
  exact ((book.image r bad).trans_le Finset.card_image_le).trans_eq Finset.card_univ

theorem Book.tight (book : Book p B k g) (core : Core p T)
    (size : Fintype.card I ≤ k+1) : apart p B g := by
  intro z width i j left right
  choose b bad using fun i => first_miss core B (g i)
  let r (u : I) := if g u∉cover p (insert z B) then z else b u
  have all (u) : r u∈Checks p ∧ g u∉cover p (insert (r u) B) := by
    rw [show r u=(if g u∉cover p (insert z B) then z else b u) from rfl]
    split
    · next h => exact ⟨width,h⟩
    exact bad u
  have eq : (Finset.univ.image r).card=(Finset.univ : Finset I).card :=
    Nat.le_antisymm Finset.card_image_le ((Finset.card_univ.trans_le size).trans (book.image r all))
  have inj := Finset.card_image_iff.mp eq
  exact inj (Finset.mem_univ i) (Finset.mem_univ j) (by simp [r,left,right])

theorem apart_book (big : k<Fintype.card I) (base : ∀ i, g i∈cover p B)
    (dis : apart p B g) : Book p B k g := by
  intro Z typed low
  by_contra! missing
  have fails (i) : ∃ z : ↥Z, g i∉cover p (insert z.val B) := by
    by_contra! ok
    apply missing i
    refine ⟨(base i).1,fun r a => ?_⟩
    rcases Finset.mem_union.mp a with old|next
    · exact (base i).2 r old
    exact (ok ⟨r,next⟩).2 r (Finset.mem_insert_self ..)
  choose r fail using fails
  have inj : Function.Injective r := by
    intro i j same
    refine dis _ (typed (r i).property) i j (fail i) ?_
    rw [same]
    exact fail j
  have n := Fintype.card_le_of_injective r inj
  rw [Fintype.card_coe] at n
  omega

theorem sharp (core : Core p T) (size : Fintype.card I=k+1) (base : ∀ i, g i∈cover p B) :
    Book p B k g ↔ apart p B g :=
  ⟨fun book => book.tight core size.le,apart_book (by omega) base⟩

omit [Fintype I] in
theorem disjoint_iff (base : ∀ i, g i∈cover p B) :
    apart p B g ↔ ∀ i j, i≠j → Disjoint (misses p (g i)) (misses p (g j)) := by
  constructor
  · intro stop i j ne
    refine Finset.disjoint_left.mpr (fun z a b => ne (stop z (checks.mpr (missed.mp a).1) i j ?_ ?_))
    · exact fun ok => (missed.mp a).2 (ok.2 _ (Finset.mem_insert_self ..))
    exact fun ok => (missed.mp b).2 (ok.2 _ (Finset.mem_insert_self ..))
  intro dis z width i j left right
  have hit (u) (bad : g u∉cover p (insert z B)) : z∈misses p (g u) := by
    refine missed.mpr ⟨checks.mp width,fun yes => bad ⟨(base u).1,fun r m => ?_⟩⟩
    rcases Finset.mem_insert.mp m with rfl|old
    · exact yes
    exact (base u).2 _ old
  exact Classical.byContradiction fun ne => Finset.disjoint_left.mp (dis i j ne)
    (hit i left) (hit j right)

theorem equality (core : Core p T) (size : Fintype.card I=k+1) :
    Book p B k g ↔ (∀ i, g i∈cover p B) ∧
      ∀ i j, i≠j → Disjoint (misses p (g i)) (misses p (g j)) := by
  constructor
  · intro book
    have dis := book.tight core size.le
    have base (i) : g i∈cover p B := by
      obtain ⟨j,fits⟩ := book ∅ (Finset.empty_subset _) (Nat.zero_le k)
      rw [Finset.union_empty] at fits
      by_contra bad
      obtain ⟨z,w,fail⟩ := first_miss core B (g j)
      have same := dis z w i j (fun ok => bad (restriction (Finset.subset_insert _ _) ok)) fail
      exact bad (same.symm ▸ fits)
    exact ⟨base,(disjoint_iff base).mp dis⟩
  rintro ⟨base,dis⟩
  exact (sharp core size base).mpr ((disjoint_iff base).mpr dis)

end
end CoastlineQ.Own.Cube.Observation
#print axioms CoastlineQ.Own.Cube.Observation.Book.bound
#print axioms CoastlineQ.Own.Cube.Observation.Book.tight
#print axioms CoastlineQ.Own.Cube.Observation.sharp
#print axioms CoastlineQ.Own.Cube.Observation.disjoint_iff
