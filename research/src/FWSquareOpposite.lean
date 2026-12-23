import FWSquarePrice

/-! No event clock supplied for the particular cell. Observe only
    the pointwise conjunction of the two opposite entries along the
    fixed mask sequence. All diagonal cells share a single trace. -/
namespace FinalWeave.SquareMask
open Complexity CoastlineQ.Own CoastlineQ.Own.Cube.OriginCut
open CoastlineQ.Own.Cube.Bundle (Record Process)
open PNP.Replay (Slot)
open SquareInfo (fibre Recover)
open scoped Classical
noncomputable section
variable {E j l b : ℕ} {m : Cube.Machines} {q : Process m}
    {A : TM j} {B : Port.Board E} (r : Record q A l B)

def trace (x : Idx E) (t : ℕ) :=
  let i := (index E x).1
  let j := (index E x).2
  let D := Press.mask (Press.opened r t)
  D i j=1 ∧ D j i=1

def diagonal (x : Idx E) := (index E x).1=(index E x).2

def tone (x : Idx E) := if diagonal x then 0 else born r x

theorem trace_iff (x : Idx E) (t : ℕ) :
    trace r x t ↔ diagonal x ∨ t≤r.clock (entry r (index E x))+1 := by
  rw [clock_entry]
  simp only [trace,Press.mask,Matrix.of_apply,ite_eq_left_iff,zero_ne_one,
    imp_false,not_not,Press.time_iff,diagonal]
  by_cases h : (index E x).1=(index E x).2
  · simp [h]
  simp only [h,Ne.symm h,false_or,or_false]
  omega

theorem determined {x y : Idx E} (eq : trace r x=trace r y) :
    tone r x=tone r y := by
  have same (t) : (diagonal x ∨ t≤r.clock (entry r (index E x))+1) ↔
      (diagonal y ∨ t≤r.clock (entry r (index E y))+1) := by
    rw [←trace_iff,←trace_iff,eq]
  let i := entry r (index E x)
  let j := entry r (index E y)
  have dia : diagonal x ↔ diagonal y := by
    have h := same (r.clock i+r.clock j+2)
    rw [or_iff_left (show ¬r.clock i+r.clock j+2 ≤ r.clock i+1 by omega),
        or_iff_left (show ¬r.clock i+r.clock j+2 ≤ r.clock j+1 by omega)] at h
    exact h
  by_cases hx : diagonal x
  · simp [tone,hx,dia.mp hx]
  have hy := mt dia.mpr hx
  have le := ((same (r.clock i+1)).mp (.inr le_rfl)).resolve_left hy
  have ge := ((same (r.clock j+1)).mpr (.inr le_rfl)).resolve_left hx
  have meet := r.injective (Nat.add_right_cancel (le_antisymm le ge))
  rw [tone,tone,ite_eq_right hx,ite_eq_right hy,born,born]
  exact congrArg (depth r) meet

def diagCell (i : Slot E) := (index E).symm (i,i)
theorem diag_inj : Function.Injective (diagCell (E:=E)) := by
  intro i j eq
  exact (Prod.mk.inj ((index E).symm.injective eq)).1

theorem is_diag (i : Slot E) : diagonal (diagCell i) := by
  simp [diagonal,diagCell]

theorem diag_at (i : Slot E) : born r (diagCell i) = depth r i := by
  simp [born,entry,diagCell]

theorem unique_diag (wide : 0<E) (i : Slot E) (x : Idx E)
    (d : diagonal x) (eq : born r x=depth r i) : x=diagCell i := by
  let j := (index E x).1
  have xj : x=diagCell j := by
    apply (index E).injective
    rw [diagCell,Equiv.apply_symm_apply]
    exact Prod.ext rfl d.symm
  rw [xj,diag_at] at eq
  have same : j=i := by
    apply distinguishes r wide
    rw [total_iff wide,event_count,event_count,eq]
  rw [xj,same]

theorem zero_count (wide : 0<E) : (fibre (tone r) 0).card=2^E := by
  have eq : fibre (tone r) 0=Finset.univ.image diagCell := by
    ext x
    rw [SquareInfo.inside,Finset.mem_image]
    constructor
    · intro h
      by_cases d : diagonal x
      · refine ⟨(index E x).1,Finset.mem_univ _,?_⟩
        apply (index E).injective
        rw [diagCell,Equiv.apply_symm_apply]
        exact Prod.ext rfl d
      rw [tone,ite_eq_right d] at h
      obtain ⟨i,hi⟩ := depth_onto r wide 0 (Nat.two_pow_pos _)
      have one : (fibre (born r) 0).card ≤ 1 := by
        rw [at_depth r wide 0 (Nat.two_pow_pos _)]
      exact ⟨i,Finset.mem_univ _,Finset.card_le_one.mp one _
        ((SquareInfo.inside ..).mpr ((diag_at r i).trans hi)) _ ((SquareInfo.inside ..).mpr h)⟩
    rintro ⟨i,_,rfl⟩
    exact ite_eq_left (is_diag i)
  rw [eq,Finset.card_image_of_injective _ diag_inj,Finset.card_univ,Fintype.card_fin]

theorem tone_count (wide : 0<E) {k : ℕ} (pos : 0<k) (lt : k<2^E) :
    (fibre (tone r) k).card=2*k := by
  obtain ⟨i,hi⟩ := depth_onto r wide k lt
  have eq : fibre (tone r) k=(fibre (born r) k).erase (diagCell i) := by
    ext x
    rw [SquareInfo.inside,Finset.mem_erase,SquareInfo.inside]
    constructor
    · intro h
      have no : ¬diagonal x := fun d => pos.ne ((ite_eq_left d :
        tone r x = 0).symm.trans h)
      rw [tone,ite_eq_right no] at h
      exact ⟨fun same => no (same.symm ▸ is_diag i),h⟩
    rintro ⟨diff,yes⟩
    have off : ¬diagonal x := fun d => diff (unique_diag r wide i x d (yes.trans hi.symm))
    rw [tone,ite_eq_right off,yes]
  rw [eq,Finset.card_erase_of_mem ((SquareInfo.inside ..).mpr ((diag_at r i).trans hi)),
    at_depth r wide k lt]
  omega

end
end FinalWeave.SquareMask
#print axioms FinalWeave.SquareMask.trace_iff
#print axioms FinalWeave.SquareMask.determined
#print axioms FinalWeave.SquareMask.zero_count
#print axioms FinalWeave.SquareMask.tone_count
