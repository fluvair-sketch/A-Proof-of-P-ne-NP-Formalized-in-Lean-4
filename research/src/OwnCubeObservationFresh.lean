import OwnCubeObservationPairing

/-! A strict gap forces a new actual answer on an explicit input.
One row outside the archived core blocks two old codes at once.
The other tests can all be chosen in that same core. -/
namespace CoastlineQ.Own.Cube.Observation
open Complexity Complexity.TM
open KnotRoundTrip.Next Feedback.Native
open FinalWeave.Cube
open Port PNP.Replay Bundle Context Plate
open Weave.OddCube (Corner)
open scoped Classical
noncomputable section

namespace Archive
variable {m : Machines} {q : Process m} {p : W} {T : Finset W} {t n k : ℕ}
    {A : W → W}

def Added (q : Process m) (A : W → W) (p : W) (T : Finset W) (t k : ℕ) :=
  ∃ (r : W) (i j : Fin (k+1)) (Z : Finset W),
    i≠j ∧ (forcedSet p).card≤t+i.val ∧ (forcedSet p).card≤t+j.val ∧
    r∉T ∧ r∈misses p (batch q p t k i) ∧ r∈misses p (batch q p t k j) ∧
    Z⊆Checks p ∧ Z.card≤k ∧ Z \ T={r} ∧
    let S := prior q p t ∪ Z
    let c := Feedback.Native.print A p S.toList
    c∈cover p S ∧ (∀ u, batch q p t k u∉cover p S) ∧ (∀ u, c≠batch q p t k u)

theorem fresh (out : Output m q p n T) (endAt : t+k<n)
    (gap : Gap p (prior q p t) k) (pick : chooses A) : Added q A p T t k := by
  have fail : ¬Book p (prior q p t) k (batch q p t k) :=
    fun win => gap.2 ((pack_iff out.final.core).mpr ⟨_,win⟩)
  have overlap : OutsideOverlap q p T t k :=
    Classical.byContradiction (fun good => fail ((off_core out endAt).mpr good))
  obtain ⟨i,j,ne,r,off,x,y⟩ := overlap
  have high (a : Fin (k+1)) : t+a.val<n := by omega
  have later (a : Fin (k+1)) (bad : r∈misses p (batch q p t k a)) :
      (forcedSet p).card≤t+a.val := by
    by_contra! early
    have h : r∈misses p (answer q p (t+a.val)) := bad
    unfold answer at h
    rw [solo ((out.phase _ (high a)).2 early),Finset.mem_singleton] at h
    exact off (h.symm ▸ (out.final.rows _ (high a)).2.1.1)
  let f (a : Fin (k+1)) := if a=i ∨ a=j then r else error q p (t+a.val)
  let Z := Finset.univ.image f
  have atI : f i=r := by simp [f]
  have atJ : f j=r := by simp [f]
  have cap : Z.card≤k := by
    have less : Z.card < (Finset.univ : Finset (Fin (k+1))).card := by
      refine lt_of_le_of_ne Finset.card_image_le fun eq => ?_
      have inj := Finset.card_image_iff.mp eq
      exact ne (inj (Finset.mem_univ _) (Finset.mem_univ _) (atI.trans atJ.symm))
    simpa using less
  have each (a) : f a∈misses p (batch q p t k a) ∧ (f a=r ∨ f a∈T) := by
    by_cases splitAt : a=i ∨ a=j
    · rw [show f a=r from ite_eq_left splitAt]
      refine ⟨?_,.inl rfl⟩
      rcases splitAt with rfl|rfl
      · exact x
      exact y
    rw [show f a=error q p (t+a.val) from ite_eq_right splitAt]
    have mem := (out.final.rows _ (high a)).2.1.1
    exact ⟨missed.mpr ⟨out.final.core.typed _ mem,(out.exact _ (high a) _ (high a)).mpr rfl⟩,
      .inr mem⟩
  have typed : Z⊆Checks p := by
    intro z present
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp present
    exact checks.mpr (missed.mp (each a).1).1
  have diff : Z \ T = {r} := by
    ext z
    rw [Finset.mem_sdiff,Finset.mem_singleton]
    constructor
    · rintro ⟨hit,no⟩
      obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hit
      exact (each a).2.resolve_right no
    rintro rfl
    exact ⟨Finset.mem_image.mpr ⟨i,Finset.mem_univ _,atI⟩,off⟩
  let S := prior q p t ∪ Z
  have good : S⊆Checks p :=
    Finset.union_subset (fun z m => checks.mpr ((out.final.prefixAt t (by omega)).1.typed z
      (List.mem_toFinset.mp m))) typed
  have success := covers.mpr (pick p S.toList
    (fun _ m => checks.mp (good (Finset.mem_toList.mp m))) (gap.1 _ typed cap))
  have wrong (a) : batch q p t k a∉cover p S := fun h =>
    (missed.mp (each a).1).2 (h.2 _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _
      (Finset.mem_univ a))))
  exact ⟨r,i,j,Z,ne,later i x,later j y,off,x,y,typed,cap,diff,
    success,wrong,fun a eq => wrong a (eq ▸ success)⟩

end Archive

end
end CoastlineQ.Own.Cube.Observation
#print axioms CoastlineQ.Own.Cube.Observation.Archive.fresh
