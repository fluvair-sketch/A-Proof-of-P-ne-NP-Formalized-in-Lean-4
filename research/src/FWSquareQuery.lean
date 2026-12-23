import FWSquareXor
import FWSquarePairs

/-! A probe chooses a clock cut using only previous probe bits. The
    extra b-bit tag is available at decoding, not for choosing a cut.
    The zero-answer path partitions the slots into at most h+1 classes. -/
namespace FinalWeave.SquareMask
open Complexity CoastlineQ.Own CoastlineQ.Own.Cube.OriginCut
open CoastlineQ.Own.Cube.Bundle (Record Process)
open PNP.Replay (Slot)
open Pairs (Input)
open SquareInfo (fibre Recover)
open scoped Classical
noncomputable section
variable {E j l h b : ℕ} {m : Cube.Machines} {q : Process m}
    {A : TM j} {B : Port.Board E} (r : Record q A l B)

def protocol (h b : ℕ) :=
  ∃ (ask : ∀ k : Fin h, Input k.val → ℕ) (history : Idx E → Input h),
    (∀ x k, history x k = probe r (index E x)
      (ask k (fun u => history x (Fin.castLE k.isLt.le u)))) ∧ Recover history b

def seen (times : Fin h → ℕ) (i : Slot E) :=
  Finset.univ.filter (fun k => i∈Press.opened r (times k))

def part (times : Fin h → ℕ) (i : Slot E) : Fin (h+1) :=
  ⟨(seen r times i).card,Nat.lt_succ_of_le (by simpa using Finset.card_le_univ (seen r times i))⟩

theorem seen_mono (times : Fin h → ℕ) {i j : Slot E} (le : r.clock i ≤ r.clock j) :
    seen r times i ⊆ seen r times j := by
  intro k m
  have hi := (Press.time_iff ..).mp (Finset.mem_filter.mp m).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Press.time_iff ..).mpr
    (hi.trans (Nat.add_le_add_right le 1))⟩

theorem same_part (times : Fin h → ℕ) (x : Cell E)
    (eq : part r times x.1=part r times x.2) (k : Fin h) :
    probe r x (times k)=false := by
  have size : (seen r times x.1).card=(seen r times x.2).card := congrArg Fin.val eq
  have same : seen r times x.1=seen r times x.2 := by
    rcases le_total (r.clock x.1) (r.clock x.2) with le|le
    · exact Finset.eq_of_subset_of_card_le (seen_mono r times le) size.ge
    exact (Finset.eq_of_subset_of_card_le (seen_mono r times le) size.le).symm
  have inside : x.1∈Press.opened r (times k) ↔ x.2∈Press.opened r (times k) := by
    have h : k∈seen r times x.1 ↔ k∈seen r times x.2 := by rw [same]
    simpa only [seen,Finset.mem_filter,Finset.mem_univ,true_and] using h
  simp [probe,bit_eq,inside]

theorem zero_path (ask : ∀ k : Fin h, Input k.val → ℕ) (history : Idx E → Input h)
    (law : ∀ x k, history x k = probe r (index E x)
      (ask k (fun u => history x (Fin.castLE k.isLt.le u)))) (x : Idx E)
    (zero : ∀ k, probe r (index E x) (ask k (fun _ => false))=false) :
    history x=fun _ => false := by
  have all (t : ℕ) (k : Fin h) (lt : k.val<t) : history x k=false := by
    induction t generalizing k with
    | zero => omega
    | succ t ih =>
      have prev : (fun u : Fin k.val => history x (Fin.castLE k.isLt.le u)) =
          (fun _ => false) := by
        funext u
        exact ih _ (show u.val<t by omega)
      rw [law x k,prev,zero k]
  exact funext fun k => all h k k.isLt

theorem lower (solves : protocol r h b) : (2^E)^2 ≤ (h+1)*2^b := by
  obtain ⟨ask,hist,law,good⟩ := solves
  let times := fun k => ask k (fun _ => false)
  let g := part r times
  let pairs := Finset.univ.filter (fun x : Cell E => g x.1=g x.2)
  let old := fibre hist (fun _ => false)
  have cap : old.card≤2^b := (SquareInfo.exact (by positivity) hist b).mp good _
  have sub : pairs ⊆ old.image (index E) := by
    intro x m
    have h := (Finset.mem_filter.mp m).2
    refine Finset.mem_image.mpr ⟨(index E).symm x,?_,Equiv.apply_symm_apply _ _⟩
    apply (SquareInfo.inside ..).mpr
    apply zero_path r ask hist law
    intro k
    rw [Equiv.apply_symm_apply]
    exact same_part r times x h k
  have room := (Finset.card_le_card sub).trans (Finset.card_image_le.trans cap)
  exact (SquarePairs.bound g).trans (Nat.mul_le_mul_left _ room)

end
end FinalWeave.SquareMask
#print axioms FinalWeave.SquareMask.same_part
#print axioms FinalWeave.SquareMask.zero_path
#print axioms FinalWeave.SquareMask.lower
