import FWSquareExact

/-! Equality fills every tag on the zero transcript. The same decoder
    cannot produce a fresh answer there even for a word off the grid.
    The native corollary explicitly requires both decoder agreement
    and passage of all relevant old rows on the extra word. -/
namespace FinalWeave.SquareMask
open Complexity KnotRoundTrip.Next Coast.Native
open CoastlineQ.Own CoastlineQ.Own.Cube.OriginCut
open CoastlineQ.Own.Cube.Bundle (Record Process)
open Feedback.Native (demand defend)
open Pairs (Input)
open SquareInfo (fibre)
open scoped Classical
noncomputable section
variable {E j l h b : ℕ} {m : Cube.Machines} {q : Process m}
    {A : TM j} {B : Port.Board E} (r : Record q A l B)
    (ask : ∀ k : Fin h, Input k.val → ℕ) (hist : Idx E → Input h)
    (law : ∀ x k, hist x k = probe r (index E x)
      (ask k (fun u => hist x (Fin.castLE k.isLt.le u))))

include law in
theorem zero_capacity :
    (2^E)^2 ≤ (h+1)*(fibre hist (fun _ => false)).card := by
  let times := fun k => ask k (fun _ => false)
  let g := part r times
  let pairs := Finset.univ.filter (fun x : Cell E => g x.1=g x.2)
  let old := fibre hist (fun _ => false)
  have sub : pairs ⊆ old.image (index E) := by
    intro x m
    refine Finset.mem_image.mpr ⟨(index E).symm x,?_,Equiv.apply_symm_apply _ _⟩
    apply (SquareInfo.inside ..).mpr
    apply zero_path r ask hist law
    intro k
    rw [Equiv.apply_symm_apply]
    exact same_part r times x (Finset.mem_filter.mp m).2 k
  exact (SquarePairs.bound g).trans
    (Nat.mul_le_mul_left _ ((Finset.card_le_card sub).trans Finset.card_image_le))

variable (full : (2^E)^2=(h+1)*2^b)
    (tag : Idx E → Input b) (read : Input h → Input b → Bits)
    (row : Idx E → Bits) (distinct : Function.Injective row)
    (correct : ∀ x, read (hist x) (tag x)=row x)

include law full distinct correct
theorem extra (v : Input b) :
    ∃ x, hist x=(fun _ => false) ∧ tag x=v ∧ read (fun _ => false) v=row x := by
  let zero : Input h := fun _ => false
  let old := fibre hist zero
  have high : 2^b≤old.card := by
    have le := zero_capacity r ask hist law
    exact Nat.le_of_mul_le_mul_left (full.symm.trans_le le) (Nat.succ_pos _)
  have at_zero (x) (m : x∈old) : read zero (tag x)=row x := by
    have hx := (SquareInfo.inside hist zero x).mp m
    exact (congrArg (fun v => read v (tag x)) hx.symm).trans (correct x)
  have inj : Set.InjOn tag (↑old : Set (Idx E)) := by
    intro x hx y hy eq
    exact distinct ((at_zero x hx).symm.trans ((congrArg (read zero) eq).trans (at_zero y hy)))
  have all : old.image tag=Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_image_of_injOn inj,Finset.card_univ]
    simpa [Input] using high
  obtain ⟨x,m,hx⟩ := Finset.mem_image.mp (show v ∈ old.image tag by rw [all];simp)
  exact ⟨x,(SquareInfo.inside ..).mp m,hx,(congrArg (read zero) hx.symm).trans (at_zero x m)⟩

theorem ticket {p c : Bits} {R : Bits → Bits}
    (valid : p∈Shore.dom) (fee : c.length≤p.length^3) (audit : Crossing.contest R)
    (v : Input b) (same : read (fun _ => false) v=defend R p c)
    (passes : ∀ x, hist x=(fun _ => false) → demand p c (row x)) :
    p∈Shore.Q := by
  obtain ⟨x,hx,_,answer⟩ := extra r ask hist law full tag read row distinct correct v
  have ok : demand p c (defend R p c) := (same.symm.trans answer).symm ▸ passes x hx
  have good : Coast.Good Shore.body Shore.width p c := by
    by_contra failed
    exact ((audit _ valid _).mp failed).2 ok
  exact (Shore.original p).mpr ⟨valid,c,fee,good⟩

end
end FinalWeave.SquareMask
#print axioms FinalWeave.SquareMask.zero_capacity
#print axioms FinalWeave.SquareMask.extra
#print axioms FinalWeave.SquareMask.ticket
