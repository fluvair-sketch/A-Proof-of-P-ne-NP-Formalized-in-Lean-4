import FWSquareInfo
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Count all ordered pairs, including the diagonal, on the same
    observation fibre.  The statement also permits empty types. -/
namespace FinalWeave.SquarePairs
open FinalWeave.SquareInfo (fibre inside)

variable {M K : ℕ}

theorem count (g : Fin M → Fin K) :
    (Finset.univ.filter (fun x : Fin M × Fin M => g x.1 = g x.2)).card =
      ∑ y : Fin K, (fibre g y).card ^ 2 := by
  let S := Finset.univ.filter (fun x : Fin M × Fin M => g x.1 = g x.2)
  have h : (S : Set (Fin M × Fin M)).MapsTo (fun x => g x.1)
      (Finset.univ : Finset (Fin K)) := fun _ _ => Finset.mem_univ _
  refine (Finset.card_eq_sum_card_fiberwise h).trans ?_
  refine Finset.sum_congr rfl fun y _ => ?_
  have eq : S.filter (fun x => g x.1=y) = fibre g y ×ˢ fibre g y := by
    ext x
    simp only [S,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_product,inside]
    exact ⟨fun z => ⟨z.2,z.1.symm.trans z.2⟩, fun z => ⟨z.1.trans z.2.symm,z.1⟩⟩
  rw [eq,Finset.card_product,sq]

theorem bound (g : Fin M → Fin K) :
    M^2 ≤ K * (Finset.univ.filter (fun x : Fin M × Fin M => g x.1 = g x.2)).card := by
  have n : (∑ y : Fin K, (fibre g y).card) = M := by
    have all : ((Finset.univ : Finset (Fin M)) : Set (Fin M)).MapsTo g
        (Finset.univ : Finset (Fin K)) := fun _ _ => Finset.mem_univ _
    have s := Finset.card_eq_sum_card_fiberwise all
    rw [Finset.card_univ,Fintype.card_fin] at s
    refine Eq.trans ?_ s.symm
    refine Finset.sum_congr rfl fun y _ => congrArg Finset.card ?_
    ext i
    simp only [inside,Finset.mem_filter,Finset.mem_univ,true_and]
  have c := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun _ : Fin K => (1 : ℕ)) (fun y => (fibre g y).card)
  rw [count]
  simpa only [one_mul,one_pow,n,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,smul_eq_mul,mul_one] using c

end FinalWeave.SquarePairs

#print axioms FinalWeave.SquarePairs.count
#print axioms FinalWeave.SquarePairs.bound
