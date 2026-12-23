import OwnPortProtocol
import OwnPortSource
import FeedbackPack

/-! Fix the native page and keep every original row test.  Layers are sets
of retained rows.  Only the distinguished subfamily is single-fault.
The program printing a repair need not stay in this subfamily. -/
namespace FinalWeave.Cube
open Complexity Complexity.TM Complexity.CircuitCode
open CoastlineQ.Own CoastlineQ.Own.Port PNP.Replay
open KnotRoundTrip.Next KnotRoundTrip.Next.Feedback.Native
open scoped Classical
noncomputable section

variable {E r h : ℕ} (b : Board E) {A R : W → W}

def live (S : Finset W) : Finset (Slot E) :=
  Finset.univ.filter (fun i => b.row i ∉ S)

theorem mem (S : Finset W) (i : Slot E) : i ∈ live b S ↔ b.row i ∉ S := by
  simp [live]

theorem cell (i : Slot E) (y : W) :
    demand b.page (b.codes i).encode y ↔ y ≠ b.row i := by
  constructor
  · intro g e
    exact (b.exactRow i y).mpr e ((Shore.applies ..).mp g).2
  · intro e
    exact (Shore.applies ..).mpr ⟨b.valid,by
      by_contra n
      exact e ((b.exactRow i y).mp n)⟩

theorem layer (S : List W) (i : Slot E) :
    agrees b.page (b.codes i).encode S ↔ i ∈ live b S.toFinset := by
  rw [mem, List.mem_toFinset]
  exact ⟨fun u k => (cell b i _).mp (u.2 _ k) rfl,
    fun u => ⟨b.short i,fun y k => (cell b i y).mpr (fun e => u (e ▸ k))⟩⟩

theorem count (S : Finset W) :
    2^E ≤ (live b S).card + S.card := by
  let U := Finset.univ.filter (fun i => b.row i ∈ S)
  have small : U.card ≤ S.card := by
    apply Finset.card_le_card_of_injOn b.row
    · intro i h
      exact (Finset.mem_filter.mp h).2
    exact b.distinct.injOn
  have split : U.card + (live b S).card = 2^E := by
    simpa only [U,live,Slot,Finset.card_univ,Fintype.card_fin] using
      (Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i : Slot E => b.row i ∈ S))
  omega

/-- The old list can be chosen adaptively, even by a different repair program. -/
theorem pressure (S : Finset W) (d : Dialogue Bool r h)
    (audit : Crossing.contest R)
    (same : ∀ i ∈ live b S, d.call (b.codes i).encode = defend R b.page (b.codes i).encode) :
    2^E ≤ S.card + 2^h*(r+1) := by
  have ok (i : Slot E) (e : i ∈ live b S) : d.call (b.codes i).encode = b.row i :=
    (same i e).trans (b.forced audit i)
  have bound := Dialogue.capacity b (by simp) d (live b S) ok
  rw [Fintype.card_bool] at bound
  have := count b S
  omega

/-- Give the actual surviving code on which any proposed smaller dialogue
disagrees with the original response. The budget is a hypothesis. -/
theorem deficit (S : Finset W) (d : Dialogue Bool r h) (audit : Crossing.contest R)
    (gap : S.card + 2^h*(r+1) < 2^E) :
    ∃ i : Slot E, agrees b.page (b.codes i).encode S.toList ∧
      d.call (b.codes i).encode ≠ defend R b.page (b.codes i).encode := by
  by_contra! no
  exact gap.not_ge (pressure b S d audit fun i hi =>
    no i ((layer b _ _).mpr (by simpa only [Finset.toList_toFinset] using hi)))

theorem offerable (S : List W) (small : S.toFinset.card < 2^E) :
    ∃ c, agrees b.page c S := by
  have z := count b S.toFinset
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < (live b S.toFinset).card by omega)
  exact ⟨_, (layer b S i).mpr hi⟩

theorem repair (a : chooses A) (audit : Crossing.contest R) (no : b.page ∉ Shore.Q)
    (S : List W) (typed : widthOK b.page S) (small : S.toFinset.card < 2^E) :
    let c := Feedback.Native.print A b.page S
    let y := defend R b.page c
    agrees b.page c S ∧ y.length = Shore.width b.page ∧ ¬demand b.page c y ∧ y ∉ S := by
  have good := a _ _ typed (offerable b S small)
  have bad := (audit b.page b.valid _).mp
    (fun g => no ((Shore.original _).mpr ⟨b.valid,_,good.1,g⟩))
  exact ⟨good,bad.1,bad.2,fun k => bad.2 (good.2 _ k)⟩

theorem moves (a : chooses A) (audit : Crossing.contest R) (no : b.page ∉ Shore.Q)
    (S : List W) (typed : widthOK b.page S) (room : S.toFinset.card + 1 < 2^E) :
    Legal b.page S (offer A b.page S) (defend R b.page) := by
  constructor
  · intro y hy
    apply a
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | u
      · exact hy
      exact typed z u
    apply offerable b
    rw [List.toFinset_cons]
    exact lt_of_le_of_lt (Finset.card_insert_le ..) room
  · intro c len
    exact (audit b.page b.valid c).mp
      (fun g => no ((Shore.original _).mpr ⟨b.valid,c,len,g⟩))

end
end FinalWeave.Cube
