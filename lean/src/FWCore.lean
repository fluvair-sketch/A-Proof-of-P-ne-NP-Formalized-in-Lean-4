import FWRubik
import OwnPortOrder

/-! A face means a proper subset of a minimal obstructing set of checks.
We quantify over ALL short words of the native checker, not just the
distinguished codes.  The minimal set is finite but not claimed to be
computable efficiently. -/
namespace FinalWeave.Cube
open Complexity Complexity.TM
open CoastlineQ.Own CoastlineQ.Own.Port PNP.Replay
open KnotRoundTrip.Next KnotRoundTrip.Next.Feedback.Native
open scoped Classical
noncomputable section
variable {E r h : ℕ} (b : Board E) {A R : W → W}

def fits (p : W) (T : Finset W) := ∃ c, agrees p c T.toList

structure Core (p : W) (T : Finset W) : Prop where
  typed : ∀ y ∈ T, y.length = Shore.width p
  whole : ¬fits p T
  face : ∀ S : Finset W, S ⊂ T → fits p S

theorem pool (w : ℕ) : ∃ U : Finset W, ∀ y, y ∈ U ↔ y.length = w := by
  refine ⟨(Finset.univ : Finset (Fin w → Bool)).image word,fun y => ⟨?_,?_⟩⟩
  · intro g
    obtain ⟨x,_,e⟩ := Finset.mem_image.mp g
    exact (congrArg List.length e.symm).trans (nbits x)
  · exact fun g => Finset.mem_image.mpr ⟨take w y,Finset.mem_univ _,raw g⟩

theorem minimal_core (no : b.page ∉ Shore.Q) : ∃ T, Core b.page T := by
  obtain ⟨U,types⟩ := pool (Shore.width b.page)
  have block : ¬fits b.page U := by
    rintro ⟨c,l,k⟩
    exact no ((Shore.original _).mpr ⟨b.valid,c,l,fun y g =>
      k y (Finset.mem_toList.mpr ((types y).mpr g))⟩)
  let D := U.powerset.filter fun T => ¬fits b.page T
  have hD : D.Nonempty := ⟨U,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (by exact le_rfl),block⟩⟩
  obtain ⟨T,g,small⟩ := Finset.exists_min_image D Finset.card hD
  obtain ⟨sub,bad⟩ := Finset.mem_filter.mp g
  have inc := Finset.mem_powerset.mp sub
  refine ⟨T,⟨fun y h => (types y).mp (inc h),bad,?_⟩⟩
  intro S proper
  by_contra n
  exact (Finset.card_lt_card proper).not_ge (small S
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (proper.1.trans inc),n⟩))

theorem inside {T : Finset W} (g : Core b.page T) (i : Slot E) : b.row i ∈ T := by
  by_contra out
  exact g.whole ⟨_,(layer b T.toList i).mpr (by rw [Finset.toList_toFinset,mem]; exact out)⟩

theorem forced_size {T : Finset W} (g : Core b.page T) : 2^E ≤ T.card := by
  have sub : Finset.univ.image b.row ⊆ T := by
    intro y h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact inside b g i
  have f := Finset.card_le_card sub
  simpa only [Finset.card_image_of_injective _ b.distinct,Slot,Finset.card_univ,
    Fintype.card_fin] using f

/-- Every face uses the very same program, but its input includes the face. -/
theorem faces {p : W} {T : Finset W} (g : Core p T) (a : chooses A)
    (S : Finset W) (proper : S ⊂ T) :
    agrees p (Feedback.Native.print A p S.toList) S.toList :=
  a _ _ (fun _ v => g.typed _ (proper.1 (Finset.mem_toList.mp v))) (g.face S proper)

theorem one_missing {p : W} {T : Finset W} (g : Core p T) (a : chooses A)
    (y : W) (hy : y ∈ T) :
    let c := Feedback.Native.print A p (T.erase y).toList
    c.length ≤ p.length^3 ∧ ∀ z ∈ T, (¬demand p c z ↔ z=y) := by
  let c := Feedback.Native.print A p (T.erase y).toList
  have f := faces g a _ (Finset.erase_ssubset hy)
  have ok (z) (v : z ∈ T) (ne : z ≠ y) : demand p c z :=
    f.2 _ (Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨ne,v⟩))
  have bad : ¬demand p c y := by
    intro hit
    apply g.whole
    refine ⟨c,f.1,fun z hz => ?_⟩
    by_cases e : z=y
    · exact e.symm ▸ hit
    exact ok z (Finset.mem_toList.mp hz) e
  exact ⟨f.1,fun z v => ⟨fun n => Classical.byContradiction fun ne => n (ok _ v ne),
    fun eq k => bad (eq ▸ k)⟩⟩

/-- At equality the actual answers of this protocol are the forced rows
on every board code. This need not give a common repair of the whole core. -/
theorem at_equality {Q : W → W → Bool} (audit : Crossing.contest R)
    (equal : 2^E = 2^h*(r+1)) {d : Dialogue Bool r h} (works : b.solves Q d)
    (no : b.page ∉ Shore.Q) (a : chooses A) :
    b.Balanced Finset.univ d ∧
    (∀ i, d.call (b.codes i).encode = defend R b.page (b.codes i).encode) ∧
    ∃ T : Finset W, Core b.page T ∧ 2^E ≤ T.card ∧
      (∀ i, b.row i ∈ T) ∧
      ∀ y ∈ T, let c := Feedback.Native.print A b.page (T.erase y).toList
               c.length ≤ b.page.length^3 ∧ ∀ z ∈ T, (¬demand b.page c z ↔ z=y) := by
  obtain ⟨T,g⟩ := minimal_core b no
  exact ⟨b.forced_order works equal,fun i => (works.2 i).trans (b.forced audit i).symm,
    T,g,forced_size b g,inside b g,one_missing g a⟩

end
end FinalWeave.Cube
