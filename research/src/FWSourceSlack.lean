import FWSourceAdaptive
import FWSourceBalance
import FWSourceBins
import FWSourceJoint

/-! Every exact strategy has unused keys on the history whose final
    answer alone is one. The decoder can be *extended* on such a key.
    This does not assert the value of an externally fixed decoder there. -/
namespace FinalWeave.SourceView
open Complexity KnotRoundTrip.Next Coast.Native
open CoastlineQ.Own CoastlineQ.Own.Cube.OriginCut
open CoastlineQ.Own.Cube.Bundle (Record Process)
open PNP.Replay (Slot)
open SquareMask (Idx Cell probe part)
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
  (size : 2^E=(h+1)*w) (full : 2^b=(h+1)*w^2)
  (last : Fin h) (endAt : last.val+1=h)

include law size full endAt

theorem late_count (good : SquareInfo.Recover hist b) :
    (fibre hist (lastBit last)).card=2*w^2 := by
  let cut := times0 ask
  let g := part r cut
  have cap := diagonal_cap r ask hist law good
  have even := SourceBalance.uniform g size (cap.trans_eq full)
  obtain ⟨i,j,ne,rule⟩ := SourceBins.bins r cut last
  let S := Finset.univ.filter (fun x : Cell E =>
    (g x.1=i ∧ g x.2=j) ∨ (g x.1=j ∧ g x.2=i))
  let layer := fibre hist (lastBit last)
  have eq : layer.image (SquareMask.index E)=S := by
    ext x
    rw [Finset.mem_image]
    constructor
    · rintro ⟨k,mem,rfl⟩
      have answers := (late_path r ask hist law last endAt k).mp ((SquareInfo.inside ..).mp mem)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(rule _).mp answers⟩
    intro mem
    refine ⟨(SquareMask.index E).symm x,?_,Equiv.apply_symm_apply _ _⟩
    apply (SquareInfo.inside ..).mpr
    apply (late_path r ask hist law last endAt _).mpr
    rw [Equiv.apply_symm_apply]
    exact (rule x).mpr (Finset.mem_filter.mp mem).2
  have count : S.card=2*w^2 := SourceBalance.crossing g even i j ne
  rw [←eq,Finset.card_image_of_injective _ (SquareMask.index E).injective] at count
  exact count

variable {row : Idx E → Bits} (distinct : Function.Injective row)
  (tag : Idx E → Input b) (read : Input h → Input b → Bits)
  (good : ∀ x, read (hist x) (tag x)=row x)
include distinct good

theorem vacancies :
    let used := (fibre hist (lastBit last)).image tag
    (Finset.univ \ used).card=(h+1-2)*w^2 := by
  intro used
  have recover := (read_iff distinct hist b).mp ⟨tag,read,good⟩
  have cnt := late_count r ask hist law size full last endAt recover
  have on (x) (mem : x∈fibre hist (lastBit last)) : read (lastBit last) (tag x)=row x := by
    rw [←(SquareInfo.inside ..).mp mem,good]
  have unique : Set.InjOn tag (↑(fibre hist (lastBit last)) : Set (Idx E)) := by
    intro x hx y hy eq
    exact distinct ((on x hx).symm.trans ((congrArg (read (lastBit last)) eq).trans (on y hy)))
  have n : used.card=2*w^2 :=
    (Finset.card_image_of_injOn unique).trans cnt
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),n]
  have sizeInput : Fintype.card (Input b)=2^b := by simp [Input]
  rw [Finset.card_univ,sizeInput,full,Nat.sub_mul]

theorem extend_last (many : 2<h+1) (fresh : Bits) :
    ∃ (v : Input b) (read' : Input h → Input b → Bits),
      (∃ z, hist z=lastBit last) ∧
      (∀ x, read' (hist x) (tag x)=row x) ∧
      read' (lastBit last) v=fresh ∧
      (∀ y t, (y,t)≠(lastBit last,v) → read' y t=read y t) := by
  have pos : 0<w := Nat.pos_of_ne_zero fun eq => by
    rw [eq,mul_zero] at size
    exact (Nat.two_pow_pos _).ne' size
  have free := vacancies r ask hist law size full last endAt distinct tag read good
  let L := fibre hist (lastBit last)
  have openKey : (Finset.univ \ L.image tag).Nonempty :=
    Finset.card_pos.mp ((show 0<(h+1-2)*w^2 from
      Nat.mul_pos (by omega) (by positivity)).trans_eq free.symm)
  obtain ⟨v,hv⟩ := openKey
  have missing := (Finset.mem_sdiff.mp hv).2
  have cnt := late_count r ask hist law size full last endAt
    ((read_iff distinct hist b).mp ⟨tag,read,good⟩)
  obtain ⟨z,hz⟩ := Finset.card_pos.mp ((show 0<2*w^2 by positivity).trans_eq cnt.symm)
  let alt := fun y t => if (y,t)=(lastBit last,v) then fresh else read y t
  refine ⟨v,alt,⟨z,(SquareInfo.inside ..).mp hz⟩,?_,ite_eq_left rfl,fun y t ne => ite_eq_right ne⟩
  intro x
  have away : (hist x,tag x) ≠ (lastBit last,v) := by
    intro hit
    exact missing (Finset.mem_image.mpr ⟨x,(SquareInfo.inside ..).mpr (Prod.mk.inj hit).1,
      (Prod.mk.inj hit).2⟩)
  exact (ite_eq_right away).trans (good x)

end
end FinalWeave.SourceView
#print axioms FinalWeave.SourceView.late_count
#print axioms FinalWeave.SourceView.vacancies
#print axioms FinalWeave.SourceView.extend_last
