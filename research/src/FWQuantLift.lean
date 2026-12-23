import FWMergeLimit

/-! Lift a cut of odd parity to a signed integer sum of exactly one.
    The only adjustment is at a designated member of the cut. -/
namespace FinalWeave.QuantLift
open PNP.Replay (Slot)
open Paid (Vec)

theorem lift {E : ℕ} (S : Finset (Slot E)) (v : Vec E)
    (i : Slot E) (mem : i ∈ S) (odd : StopParity.part S v ≠ 0) :
    ∃ z : Slot E → ℤ, (∑ k ∈ S, z k)=1 ∧ ∀ k, (z k : ZMod 2)=v k := by
  let a : Slot E → ℤ := fun k => ((v k).val : ℤ)
  have up (k : Slot E) : (a k : ZMod 2) = v k := by
    rw [show a k = ((v k).val : ℤ) from rfl, Int.cast_natCast, ZMod.natCast_zmod_val]
  have one : StopParity.part S v=1 :=
    (by decide : ∀ t : ZMod 2, t ≠ 0 → t = 1) _ odd
  let adjust := 1 - ∑ k ∈ S, a k
  have zero : (adjust : ZMod 2) = 0 := by
    simp only [adjust,Int.cast_sub,Int.cast_one,Int.cast_sum,up]
    rw [←StopParity.part,one,sub_self]
  refine ⟨fun k => a k + if k=i then adjust else 0,?_,?_⟩
  · rw [Finset.sum_add_distrib,Finset.sum_ite_eq' _ i]
    rw [ite_eq_left mem]
    unfold adjust
    abel
  intro k
  by_cases h : k=i <;> simp [h,up,zero]

end FinalWeave.QuantLift
#print axioms FinalWeave.QuantLift.lift
