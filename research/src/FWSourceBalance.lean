import FWSquarePairs

/-! Saturating the ordered-pair bound forces all fibres to have
    the specified size. The counts allow empty fibres and types. -/
namespace FinalWeave.SourceBalance
open FinalWeave.SquareInfo (fibre inside)

variable {M K w : ℕ}

private theorem strict {a b : ℕ} (ne : a ≠ b) : 2*a*b < a^2+b^2 := by
  rcases lt_or_gt_of_ne ne with h|h
  · obtain ⟨t,e⟩ := Nat.exists_eq_add_of_lt h
    rw [e]
    nlinarith
  obtain ⟨t,e⟩ := Nat.exists_eq_add_of_lt h
  rw [e]
  nlinarith

theorem uniform (g : Fin M → Fin K) (size : M=K*w)
    (cap : (Finset.univ.filter (fun x : Fin M × Fin M => g x.1 = g x.2)).card ≤ K*w^2) :
    ∀ i, (fibre g i).card=w := by
  have n : (∑ y : Fin K, (fibre g y).card) = M := by
    have all : ((Finset.univ : Finset (Fin M)) : Set (Fin M)).MapsTo g
        (Finset.univ : Finset (Fin K)) := fun _ _ => Finset.mem_univ _
    have s := Finset.card_eq_sum_card_fiberwise all
    rw [Finset.card_univ,Fintype.card_fin] at s
    refine Eq.trans ?_ s.symm
    refine Finset.sum_congr rfl fun y _ => congrArg Finset.card ?_
    ext i
    simp only [inside,Finset.mem_filter,Finset.mem_univ,true_and]
  rw [SquarePairs.count] at cap
  intro i
  by_contra ne
  have h : (∑ y : Fin K, 2*w*(fibre g y).card) <
      ∑ y : Fin K, (w^2+(fibre g y).card^2) :=
    Finset.sum_lt_sum (fun _ _ => two_mul_le_add_sq _ _)
      ⟨i,Finset.mem_univ _,strict (Ne.symm ne)⟩
  rw [←Finset.mul_sum,n.trans size,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,smul_eq_mul] at h
  exact h.not_ge ((Nat.add_le_add_left cap _).trans_eq (by ring))

theorem crossing (g : Fin M → Fin K) (size : ∀ i, (fibre g i).card=w)
    (i j : Fin K) (diff : i≠j) :
    (Finset.univ.filter (fun x : Fin M × Fin M =>
      (g x.1=i ∧ g x.2=j) ∨ (g x.1=j ∧ g x.2=i))).card=2*w^2 := by
  let box (a b : Fin K) := fibre g a ×ˢ fibre g b
  have shapes : (Finset.univ.filter (fun x : Fin M × Fin M =>
      (g x.1=i ∧ g x.2=j) ∨ (g x.1=j ∧ g x.2=i))) = box i j ∪ box j i := by
    ext x
    simp only [box,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_union,
      Finset.mem_product,inside]
  have apart : Disjoint (box i j) (box j i) := by
    refine Finset.disjoint_left.mpr fun x h k => ?_
    have a := (inside ..).mp (Finset.mem_product.mp h).1
    have b := (inside ..).mp (Finset.mem_product.mp k).1
    exact diff (a.symm.trans b)
  rw [shapes,Finset.card_union_of_disjoint apart]
  simp only [box,Finset.card_product,size,sq,two_mul]

end FinalWeave.SourceBalance
#print axioms FinalWeave.SourceBalance.uniform
#print axioms FinalWeave.SourceBalance.crossing
