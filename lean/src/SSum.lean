import UClosed

/-! Variant of the counter admitting any word response on the
auxiliary strands. Its product of weights need only match the standard
test product, not each individual test. -/
namespace KnotRoundTrip.Next.Universal.Switch
open KnotRoundTrip.Next.Universal.Small (Shade Tuple Test F Seam Aux live ready move fixes coin
  response countAll solutions)
open scoped Classical
open Finset
noncomputable section
variable {I : Type} [Fintype I]

def compatible (g : Tuple I → Test I → S) (K : Seam I) (P : Tuple I → Prop) :=
  ∀ u v, (∀ j, live (v j)=false) →
    (K u v ↔ P u ∧ ∀ j, move (g u j) (v j)=v j)

theorem sum {P : Tuple I → Prop} {K : Seam I} {g : Tuple I → Test I → S}
    (h : compatible g K P)
    (idx : I → Fin 5)
    (measure : ∀ u, (∏ j, ((fixes (g u j)).card : F))=Small.productWeight idx u) :
    (countAll K:F)=response idx P := by
  rw [countAll,Nat.cast_sum,response]
  apply Finset.sum_congr rfl
  intro u _
  rw [← measure,Nat.cast_sum]
  simp_rw [←Small.single_sum]
  rw [Fintype.prod_sum (κ:=fun _ : Test I => Shade)]
  have sumIf : ∀ (A : Prop) [Decidable A] (f : Aux I → F),
      (if A then ∑ v, f v else 0)=∑ v, if A then f v else 0 := by
    intro A inst f;by_cases v : A <;> simp [v]
  rw [sumIf]
  apply Finset.sum_congr rfl
  intro v _
  rw [Nat.cast_ite,Nat.cast_zero,Nat.cast_prod]
  simp_rw [Small.selector]
  by_cases q : ∀ j, live (v j)=false
  · have e : (∏ j, if live (v j) then (0:F) else 1)=1 :=
      prod_eq_one fun j _ => ite_eq_right (by simp [q j])
    rw [e]
    simp only [coin,Fintype.prod_boole,ready,q,true_and]
    by_cases a : P u <;> simp [h u v q,a]
  obtain ⟨j,no⟩ := not_forall.mp q
  have l : live (v j)=true := Bool.eq_true_of_not_eq_false no
  have a : (∏ i, if live (v i) then (0:F) else 1)=0 :=
    prod_eq_zero (mem_univ j) (ite_eq_left l)
  have b : (∏ i, coin (g u i) (v i))=0 :=
    prod_eq_zero (mem_univ j) (ite_eq_right (fun t => no t.1))
  rw [a,b];simp

theorem signal {idx : I → Fin 5} {P : Tuple I → Prop} {K : Seam I} {g : Tuple I → Test I → S}
    (rounds : 10∣Fintype.card (Name I))
    (h : compatible g K P)
    (measure : ∀ u, (∏ j, ((fixes (g u j)).card : F))=Small.productWeight idx u)
    (quiet : ∀ u, Small.Quiet u → P u) (good : Prop)
    (ok : ∀ p, P (Small.shifted idx p) ↔ good) :
    (countAll K:F)=if good then 6 else 1 := by
  have no (p : S) : ¬ Small.Quiet (Small.shifted idx p) := by
    rw [Small.Quiet,Small.values];exact Frame.nonflat idx p
  have a := Small.lost idx Small.Quiet (fun _ h => h) False (fun p => iff_false_intro (no p))
  rw [Small.flat_value idx rounds,ite_eq_right (not_false)] at a
  have b := Small.lost idx P quiet good ok
  rw [a] at b
  rw [sum h idx measure]
  by_cases j : good
  · rw [ite_eq_left j,add_zero] at b
    rw [ite_eq_left j,← b]
    decide +kernel
  rw [ite_eq_right j] at b ⊢
  exact add_right_cancel b.symm

end
end KnotRoundTrip.Next.Universal.Switch
