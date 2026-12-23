import FWSquarePrice

/-! A probe compares two transposed cells at one public time. This is
    a bit of the varying correction, also readable on the original mask.
    The single fixed mask of FWRefundTag is not an oracle for such probes. -/
namespace FinalWeave.SquareMask
open Complexity CoastlineQ.Own CoastlineQ.Own.Cube.OriginCut
open CoastlineQ.Own.Cube.Bundle (Record Process)
open PNP.Replay (Slot)
open scoped Classical
noncomputable section
variable {E j l : ℕ} {m : Cube.Machines} {q : Process m}
    {A : TM j} {B : Port.Board E} (r : Record q A l B)

theorem skew (S : Finset (Slot E)) (i j : Slot E) :
    credit S i j-credit S j i=4*(S.card:ℝ)*(flag S i-flag S j) := by
  simp only [credit,Matrix.of_apply]
  ring

def bit (S : Finset (Slot E)) (i j : Slot E) : Bool :=
  decide (credit S i j≠credit S j i)

theorem bit_eq (S : Finset (Slot E)) (i j : Slot E) :
    bit S i j = (decide (i∈S) ^^ decide (j∈S)) := by
  by_cases a : i∈S <;> by_cases b : j∈S
  · simp [bit,credit,flag,a,b]
  · have nz : (0:ℝ)<S.card := by exact_mod_cast Finset.card_pos.mpr ⟨i,a⟩
    simp [bit,credit,flag,a,b,nz.ne']
  · have nz : (0:ℝ)<S.card := by exact_mod_cast Finset.card_pos.mpr ⟨j,b⟩
    simp [bit,credit,flag,a,b,nz.ne']
  simp [bit,credit,flag,a,b]

theorem mask_bit (S : Finset (Slot E)) (i j : Slot E) :
    bit S i j=decide (Press.mask S i j ≠ Press.mask S j i) := by
  rw [bit_eq]
  by_cases h : i=j
  · subst j;simp
  by_cases a : i∈S <;> by_cases b : j∈S <;>
    simp [Press.mask,h,Ne.symm h,a,b]

def probe (x : Cell E) (t : ℕ) : Bool :=
  bit (Press.opened r t) x.1 x.2

theorem event_flip (x : Cell E) (i : Slot E) :
    (probe r x (r.clock i+1) ^^ probe r x (r.clock i+2)) =
      (decide (x.1=i) ^^ decide (x.2=i)) := by
  obtain ⟨next,off⟩ := Press.one_step r i
  obtain ⟨j,k⟩ := x
  simp only [probe,bit_eq,next,Finset.mem_insert]
  by_cases a : j=i <;> by_cases b : k=i <;> simp [a,b,off]

theorem order_le (i j : Slot E) :
    r.clock i≤r.clock j → depth r j≤depth r i :=
  fun le => Finset.card_le_card (smaller r (Nat.add_le_add_right le 2))

theorem order_iff (i j : Slot E) :
    depth r j≤depth r i ↔ r.clock i≤r.clock j := by
  refine ⟨fun h => ?_,order_le r i j⟩
  by_contra! bad
  have sub : Press.opened r (r.clock j+2) ⊆ Press.opened r (r.clock i+2) := by
    have other := smaller r (Nat.add_le_add_right bad.le 2)
    exact (Finset.eq_of_subset_of_card_le other h).symm.subset
  have yes : i∈Press.opened r (r.clock j+2) := (Press.time_iff ..).mpr (by omega)
  exact (Press.one_step r i).2 (sub yes)

def position (i : Slot E) : Fin (2^E) := ⟨depth r i,depth_lt r i⟩

theorem position_inj : Function.Injective (position r) := by
  intro i j eq
  have h : depth r i=depth r j := congrArg Fin.val eq
  exact r.injective (le_antisymm ((order_iff r i j).mp h.ge) ((order_iff r j i).mp h.le))

theorem cut (wide : 0<E) (v : ℕ) (pos : 0<v) (le : v≤2^E) :
    ∃ t, ∀ i, i∈Press.opened r t ↔ depth r i<v := by
  obtain ⟨j,h⟩ := depth_onto r wide (v-1) (by omega)
  refine ⟨r.clock j+1,fun i => ?_⟩
  rw [Press.time_iff,Nat.add_le_add_iff_right,←order_iff,h]
  omega

end
end FinalWeave.SquareMask
#print axioms FinalWeave.SquareMask.skew
#print axioms FinalWeave.SquareMask.bit_eq
#print axioms FinalWeave.SquareMask.mask_bit
#print axioms FinalWeave.SquareMask.event_flip
#print axioms FinalWeave.SquareMask.position_inj
#print axioms FinalWeave.SquareMask.cut
