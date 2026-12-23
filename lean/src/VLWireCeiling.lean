import VLWireFloor
import WordCover

/-!
A single fixed candidate dictionary for every source of length at most
L, of size at most (L+1)^2 2^s when L ≤ s². Compose with parity tests
only on this dictionary. Neither the dictionary nor the XOR masks are
claimed to have uniform efficient descriptions.
-/
namespace VerifierLift.Sparse
noncomputable section
open scoped Classical
open Complexity Complexity.SAT Finset
open Source (Word)
open VerifierLift.Tables VerifierLift.Area
open Parity (F Aff)
variable {n m L q s : ℕ}

def Covers (A : Finset (Index L)) := ∀ x : Word, x.length ≤ L →
  x ∈ ThreeSAT.language → ∃ a ∈ A, ThreeSAT.Witness x a.val

theorem dictionary (sq : L ≤ s^2) :
    ∃ A : Finset (Index L), A.card ≤ (L+1)^2 * 2^s ∧ Covers A := by
  obtain ⟨d,small,all⟩ := union_words sq
  let A := univ.filter (fun a : Index L => a.val ∈ d)
  have card : A.card ≤ d.card := by
    refine card_le_card_of_injOn (fun a : Index L => a.val) ?_ ?_
    · exact fun a h => (mem_filter.mp h).2
    · exact fun _ _ _ _ eq => Subtype.ext eq
  refine ⟨A,card.trans small,?_⟩
  intro x len sat
  obtain ⟨w,mem,h⟩ := all x len sat
  have lw := (ThreeSAT.witness_length_le _ _ h).trans (Nat.succ_le_succ len)
  let a : Index L := ⟨w,mem_keySet.mpr ⟨lw,trivial⟩⟩
  exact ⟨a,mem_filter.mpr ⟨mem_univ _,mem⟩,h⟩

theorem correct {A : Finset (Index L)} (h : Covers A) {x : Word} (le : x.length ≤ L)
    (hq : 15 ≤ q) : (present A x).1 ≠ 0 ↔ x ∈ Source.expensive q := by
  rw [Source.threshold hq]
  constructor
  · intro nz
    by_contra no
    apply nz
    funext a
    have bad : ¬ ThreeSAT.Witness x a.val.val := fun ok =>
      no ((ThreeSAT.mem_language_iff_witness x).mpr ⟨_,ok⟩)
    simp [present,tab,bad]
  · intro yes e
    obtain ⟨a,mem,ok⟩ := h _ le yes
    have bad := congrFun e ⟨a,mem⟩
    simp [present,tab,ok] at bad

theorem cheap {A : Finset (Index L)} (h : Covers A) (hm : 0 < m) (size : L ≤ m^4)
    (hq : 15 ≤ q) : Solves A q (8*m^3) := by
  let desc := fun (z : Description L) (i : ↥A) => meaning z i.val
  obtain ⟨f,comp,z,dec⟩ := Parity.short_description desc (description_bound hm size)
  have proj : Aff (fun x : Input A => x.1) := by intro x y; simp
  refine ⟨_,comp.pull proj,fun x len => ?_⟩
  change f (present A x).1 ≠ 0 ↔ _
  rw [← correct h len hq]
  by_cases empty : (present A x).1 = 0
  · simp [empty,z]
  · have nonz : tab L x ≠ 0 := fun no => empty (by funext a;exact congrFun no a.val)
    obtain ⟨d,eq⟩ := represents len nonz
    have mem : (present A x).1 ∈ Set.range desc :=
      ⟨d,funext fun a => congrFun eq a.val⟩
    exact not_congr (dec _ mem)

theorem upper (sq : L ≤ s^2) (hm : 0 < m) (size : L ≤ m^4) (hq : 15 ≤ q) :
    ∃ A : Finset (Index L), A.card ≤ (L+1)^2 * 2^s ∧ Solves A q (8*m^3) := by
  obtain ⟨A,le,ok⟩ := dictionary sq
  exact ⟨A,le,cheap ok hm size hq⟩

end
end VerifierLift.Sparse
