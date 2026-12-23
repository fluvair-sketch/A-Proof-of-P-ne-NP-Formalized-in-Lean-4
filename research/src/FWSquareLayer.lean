import FWSquareChain

/-! A precise conditional reading of (M-d)^2. A cell is an ordered
    pair of slots. Supply the credit at the first event when both slots
    have opened. This is extra information, not a given archive field. -/
namespace FinalWeave.SquareMask
open Complexity CoastlineQ.Own CoastlineQ.Own.Cube.OriginCut
open CoastlineQ.Own.Cube.Bundle (Record Process)
open PNP.Replay (Slot)
open SquareInfo (fibre Recover)
open scoped Classical
noncomputable section
variable {E j l b : ℕ} {m : Cube.Machines} {q : Process m}
    {A : TM j} {B : Port.Board E} (r : Record q A l B)

abbrev Cell (E : ℕ) := Slot E × Slot E
def index (E : ℕ) : Fin ((2^E)^2) ≃ Cell E :=
  Fintype.equivOfCardEq (by simp [Cell,Slot,pow_two])

def layer (i : Slot E) :=
  let U := Press.opened r (r.clock i+1)
  let V := Press.opened r (r.clock i+2)
  (U ×ˢ U) \ (V ×ˢ V)

def entry (x : Cell E) : Slot E :=
  if r.clock x.1 ≤ r.clock x.2 then x.1 else x.2

theorem clock_entry (x : Cell E) :
    r.clock (entry r x) = min (r.clock x.1) (r.clock x.2) := by
  unfold entry
  split
  · exact (min_eq_left (by assumption)).symm
  exact (min_eq_right (by omega)).symm

theorem in_layer (i : Slot E) (x : Cell E) :
    x∈layer r i ↔ entry r x=i := by
  rw [←r.injective.eq_iff,clock_entry]
  simp only [layer,Finset.mem_sdiff,Finset.mem_product,Press.time_iff]
  omega

theorem layer_count (i : Slot E) :
    (layer r i).card=2*(Press.opened r (r.clock i+2)).card+1 := by
  let U := Press.opened r (r.clock i+1)
  let V := Press.opened r (r.clock i+2)
  have sub : V ⊆ U := smaller r (by omega)
  have prod : V ×ˢ V ⊆ U ×ˢ U := Finset.product_subset_product sub sub
  obtain ⟨step,no⟩ := Press.one_step r i
  have plus : U.card=V.card+1 := by
    unfold U V
    rw [step,Finset.card_insert_of_notMem no]
  have h := Finset.card_sdiff_add_card_eq_card prod
  rw [Finset.card_product,Finset.card_product,plus] at h
  change ((U ×ˢ U) \ (V ×ˢ V)).card=2*V.card+1
  nlinarith

theorem gain (i : Slot E) :
    total (Press.opened r (r.clock i+1)) - total (Press.opened r (r.clock i+2)) =
      4*((2:ℝ)^E-1)*((layer r i).card:ℝ) := by
  rw [layer_count,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  exact odd_step r i

def at_event (k : Fin ((2^E)^2)) : ℝ :=
  total (Press.opened r (r.clock (entry r (index E k))+1))

theorem count_seen (wide : 0<E) (i : Slot E) :
    (fibre (at_event r) (total (Press.opened r (r.clock i+1)))).card=(layer r i).card := by
  let U := fibre (at_event r) (total (Press.opened r (r.clock i+1)))
  have eq : U.image (index E) = layer r i := by
    ext x
    rw [in_layer,Finset.mem_image]
    constructor
    · rintro ⟨k,mem,rfl⟩
      exact distinguishes r wide ((SquareInfo.inside _ _ _).mp mem)
    intro use
    refine ⟨(index E).symm x,(SquareInfo.inside _ _ _).mpr ?_,(index E).apply_symm_apply x⟩
    rw [at_event,Equiv.apply_symm_apply,use]
  exact (Finset.card_image_of_injective U (index E).injective).symm.trans
    (congrArg Finset.card eq)

theorem last_size :
    ∃ i : Slot E, (layer r i).card+1=2*2^E := by
  have non : (Finset.univ : Finset (Slot E)).Nonempty :=
    ⟨⟨0,Nat.two_pow_pos _⟩,Finset.mem_univ _⟩
  obtain ⟨i,_,first⟩ := Finset.exists_min_image Finset.univ r.clock non
  have full : Press.opened r (r.clock i+1)=Finset.univ :=
    Finset.eq_univ_of_forall fun j => (Press.time_iff ..).mpr
      (Nat.succ_le_succ (first j (Finset.mem_univ _)))
  obtain ⟨step,no⟩ := Press.one_step r i
  have equal := congrArg Finset.card (step.symm.trans full)
  rw [Finset.card_insert_of_notMem no,Finset.card_univ,Fintype.card_fin] at equal
  refine ⟨i,?_⟩
  rw [layer_count]
  omega

theorem maximum (i : Slot E) : (layer r i).card+1≤2*2^E := by
  obtain ⟨step,no⟩ := Press.one_step r i
  have le := Finset.card_le_univ (Press.opened r (r.clock i+1))
  rw [step,Finset.card_insert_of_notMem no,Fintype.card_fin] at le
  rw [layer_count]
  omega

theorem exact_threshold (wide : 0<E) :
    Recover (at_event r) b ↔ E+1≤b := by
  rw [SquareInfo.exact (by positivity)]
  constructor
  · intro rule
    obtain ⟨i,h⟩ := last_size r
    have le := rule (total (Press.opened r (r.clock i+1)))
    rw [count_seen r wide] at le
    by_contra! fail
    have small := Nat.pow_le_pow_right (by decide : 0<2) (by omega : b≤E)
    have big := Nat.one_lt_two_pow wide.ne'
    omega
  intro size y
  by_cases non : (fibre (at_event r) y).Nonempty
  · obtain ⟨k,m⟩ := non
    have eq := (SquareInfo.inside _ _ _).mp m
    let i := entry r (index E k)
    rw [←eq,show at_event r k=total (Press.opened r (r.clock i+1)) from rfl,
      count_seen r wide]
    have cap := maximum r i
    have enough := Nat.pow_le_pow_right (by decide : 0<2) size
    rw [pow_succ] at enough
    omega
  rw [Finset.not_nonempty_iff_eq_empty.mp non,Finset.card_empty]
  exact Nat.zero_le _

end
end FinalWeave.SquareMask
#print axioms FinalWeave.SquareMask.in_layer
#print axioms FinalWeave.SquareMask.layer_count
#print axioms FinalWeave.SquareMask.gain
#print axioms FinalWeave.SquareMask.count_seen
#print axioms FinalWeave.SquareMask.last_size
#print axioms FinalWeave.SquareMask.maximum
#print axioms FinalWeave.SquareMask.exact_threshold
