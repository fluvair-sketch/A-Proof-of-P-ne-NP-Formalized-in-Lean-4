import FWSourceLast

/-! The last query is chosen before its answer. An otherwise zero
    transcript follows the same adaptive path through that query. -/
namespace FinalWeave.SourceView
open Complexity KnotRoundTrip.Next Coast.Native
open CoastlineQ.Own CoastlineQ.Own.Cube.OriginCut
open CoastlineQ.Own.Cube.Bundle (Record Process)
open PNP.Replay (Slot)
open SquareMask (Idx Cell probe)
open SquareInfo (fibre)
open Pairs (Input)
open scoped Classical
noncomputable section
variable {E h b w j l : ℕ} {m : Cube.Machines} {q : Process m}
  {A : TM j} {B : Port.Board E}
  (r : Record q A l B) (ask : ∀ k : Fin h, Input k.val → ℕ)
  (hist : Idx E → Input h)
  (law : ∀ x k, hist x k = probe r (SquareMask.index E x)
    (ask k (fun u => hist x (Fin.castLE k.isLt.le u))))

def times0 (ask : ∀ k : Fin h, Input k.val → ℕ) (k : Fin h) := ask k (fun _ => false)
def lastBit (last : Fin h) : Input h := fun k => decide (k=last)

include law
theorem late_path (last : Fin h) (endAt : last.val+1=h) (x : Idx E) :
    hist x=lastBit last ↔
      ∀ k, probe r (SquareMask.index E x) (times0 ask k)=decide (k=last) := by
  have before (k : Fin h)
      (pre : ∀ i : Fin k.val, hist x (Fin.castLE k.isLt.le i)=lastBit last (Fin.castLE k.isLt.le i)) :
      hist x k=probe r (SquareMask.index E x) (times0 ask k) := by
    have zero : (fun i : Fin k.val => hist x (Fin.castLE k.isLt.le i))=fun _ => false := by
      funext i
      have diff : Fin.castLE k.isLt.le i ≠ last := fun eq => by
        have val : i.val=last.val := congrArg Fin.val eq
        omega
      exact (pre i).trans (decide_eq_false diff)
    rw [law x k,zero]
    rfl
  constructor
  · intro eq k
    exact (before k (fun i => congrFun eq _)).symm.trans (congrFun eq k)
  intro data
  have atIndex (t : ℕ) (k : Fin h) (lt : k.val<t) : hist x k=lastBit last k := by
    induction t generalizing k with
    | zero => omega
    | succ t ih =>
      exact (before k (fun i => ih _ (show i.val<t by omega))).trans (data k)
  exact funext fun k => atIndex h k k.isLt

theorem diagonal_cap (good : SquareInfo.Recover hist b) :
    let g := SquareMask.part r (times0 ask)
    (Finset.univ.filter (fun x : Cell E => g x.1=g x.2)).card≤2^b := by
  intro g
  let pairs := Finset.univ.filter (fun x : Cell E => g x.1=g x.2)
  let old := fibre hist (fun _ => false)
  have cap : old.card≤2^b := (SquareInfo.exact (by positivity) hist b).mp good _
  have sub : pairs ⊆ old.image (SquareMask.index E) := by
    intro x mem
    refine Finset.mem_image.mpr ⟨(SquareMask.index E).symm x,?_,Equiv.apply_symm_apply _ _⟩
    apply (SquareInfo.inside ..).mpr
    apply SquareMask.zero_path r ask hist law
    intro k
    rw [Equiv.apply_symm_apply]
    exact SquareMask.same_part r (times0 ask) x (Finset.mem_filter.mp mem).2 k
  exact (Finset.card_le_card sub).trans (Finset.card_image_le.trans cap)

end
end FinalWeave.SourceView
#print axioms FinalWeave.SourceView.late_path
#print axioms FinalWeave.SourceView.diagonal_cap
