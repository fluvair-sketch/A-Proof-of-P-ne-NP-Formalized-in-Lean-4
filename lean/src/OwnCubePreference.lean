import OwnCubeCommon
import OwnCubeChoose

/-! One fixed list machine and one fixed global row algorithm.
As long as a mandatory row is missing, the preferred code has a
single defect. That defect then belongs to every minimal core,
without any additional core parameter in the programs. -/
namespace CoastlineQ.Own.Cube
open Complexity Complexity.CircuitCode
open KnotRoundTrip.Next Feedback.Native
open FinalWeave.Cube
open Port
open PNP.Replay
open scoped Classical
noncomputable section

variable {p y : W} {A R : W → W} {S : List W} {T : Finset W} {E : ℕ}

private theorem represented (p : W) : ∃ D : Finset W, ∀ z, z∈D ↔ Common p z := by
  obtain ⟨U,h⟩ := pool (Shore.width p)
  refine ⟨U.filter (Common p),fun z => ?_⟩
  rw [Finset.mem_filter,h]
  exact ⟨And.right,fun a => ⟨a.1,a⟩⟩

def forcedSet (p : W) : Finset W := Classical.choose (represented p)
theorem member : y∈forcedSet p ↔ Common p y := Classical.choose_spec (represented p) y

theorem all_cores (core : Core p T) : forcedSet p⊆T :=
  fun _ h => (member.mp h).2 T core

theorem mandatory_size (b : Board E) (side : Middle b y) :
    2^E+1≤(forcedSet b.page).card := by
  let U := Finset.univ.image b.row
  have fresh : y∉U := by
    intro h
    obtain ⟨i,_,eq⟩ := Finset.mem_image.mp h
    exact side.outside i eq
  have sub : insert y U⊆forcedSet b.page := by
    intro z hit
    rcases Finset.mem_insert.mp hit with rfl | h
    · exact member.mpr (compulsory side.extra)
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact member.mpr (compulsory (main_row b i))
  have n := Finset.card_le_card sub
  rw [Finset.card_insert_of_notMem fresh] at n
  simpa only [U,Finset.card_image_of_injective _ b.distinct,Slot,Finset.card_univ,
    Fintype.card_fin] using n

theorem some_fault (valid : p∈Shore.dom) (no : p∉Shore.Q) (typed : widthOK p S)
    (room : ¬forcedSet p⊆S.toFinset) :
    ∃ c, agrees p c S ∧ Solo p c := by
  obtain ⟨z,inAll,out⟩ := Finset.not_subset.mp room
  obtain ⟨c,fee,w,only⟩ := (mandatory_iff valid no).mp (member.mp inAll)
  refine ⟨c,⟨fee,fun v l => ?_⟩,z,w,only⟩
  by_contra bad
  exact out (List.mem_toFinset.mpr (((only v (typed _ l)).mp bad) ▸ l))

def reply (A R : W → W) (p : W) (S : List W) := defend R p (Feedback.Native.print A p S)

theorem respond (valid : p∈Shore.dom) (no : p∉Shore.Q) (f : Prefers A)
    (audit : Crossing.contest R) (typed : widthOK p S) (room : ¬forcedSet p⊆S.toFinset) :
    agrees p (Feedback.Native.print A p S) S ∧
    Fault p (Feedback.Native.print A p S) (reply A R p S) ∧
    reply A R p S∈forcedSet p ∧ reply A R p S∉S.toFinset := by
  obtain ⟨pass,y,len,only⟩ := f p S typed (some_fault valid no typed room)
  have hit : Fault p (Feedback.Native.print A p S) y := ⟨pass.1,len,only⟩
  have eq : reply A R p S=y := forced_answer valid audit hit
  rw [eq]
  exact ⟨pass,hit,member.mpr (compulsory hit),
    fun m => (only y len).mpr rfl (pass.2 _ (List.mem_toFinset.mp m))⟩

theorem face_exact (valid : p∈Shore.dom) (no : p∉Shore.Q) (f : Prefers A)
    (audit : Crossing.contest R) (core : Core p T) (required : y∈forcedSet p) :
    let c := Feedback.Native.print A p (T.erase y).toList
    agrees p c (T.erase y).toList ∧ Fault p c y ∧ defend R p c=y := by
  have room : ¬forcedSet p⊆(T.erase y).toList.toFinset := by
    rw [Finset.toList_toFinset]
    exact fun sub => Finset.notMem_erase y T (sub required)
  have typed : widthOK p (T.erase y).toList :=
    fun r h => core.typed r (Finset.mem_erase.mp (Finset.mem_toList.mp h)).2
  obtain ⟨g,hit,fresh,out⟩ := respond valid no f audit typed room
  rw [Finset.toList_toFinset] at out
  have eq : reply A R p (T.erase y).toList=y :=
    Classical.byContradiction fun ne => out (Finset.mem_erase.mpr ⟨ne,all_cores core fresh⟩)
  rw [eq] at hit
  exact ⟨g,hit,eq⟩

theorem in_core (valid : p∈Shore.dom) (no : p∉Shore.Q) (f : Prefers A)
    (audit : Crossing.contest R) (typed : widthOK p S)
    (cap : S.toFinset.card+1<(forcedSet p).card)
    (cycle : Feedback.Native.Ring (Shore.width p) (offer A p S) (defend R p)) :
    cycle.failures⊆forcedSet p := by
  intro z h
  obtain ⟨r,memberOf,rfl⟩ := Finset.mem_image.mp h
  have type' : widthOK p (r::S) := by
    intro v l
    rcases List.mem_cons.mp l with rfl|m
    · exact cycle.actual memberOf
    exact typed _ m
  have low : ¬forcedSet p⊆(r::S).toFinset := by
    rw [List.toFinset_cons]
    exact fun s => cap.not_ge ((Finset.card_le_card s).trans (Finset.card_insert_le _ _))
  exact (respond valid no f audit type' low).2.2.1

end
end CoastlineQ.Own.Cube
#print axioms CoastlineQ.Own.Cube.respond
#print axioms CoastlineQ.Own.Cube.face_exact
#print axioms CoastlineQ.Own.Cube.in_core
