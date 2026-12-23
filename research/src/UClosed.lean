import UQuiet
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

/-! Sum over *all* initial colours of all strands. No restrictions on
the trace relation when any auxiliary tester has active colour. The
single fixed knot pattern removes precisely those summands modulo 11. -/
namespace KnotRoundTrip.Next.Universal.Small
open scoped Classical
open Finset
noncomputable section
variable {I : Type} [Fintype I]

def ready (g : S) (a : Shade) := live a=false ∧ move g a=a
def coin (g : S) (a : Shade) : F := if ready g a then 1 else 0
theorem single_sum (g : S) : (∑ a, coin g a) = ((fixes g).card:F) := by
  have e : (univ.filter (ready g))=(fixes g).image (fun p => Sum.inr p : Passive → Shade) := by
    ext a
    rw [mem_filter]
    cases a with
    | inl a => simp [ready,live]
    | inr a =>
      rw [mem_image]
      simp [ready,fixes,move,live]
  unfold coin
  rw [sum_boole,e,card_image_of_injective _ Sum.inr_injective]

abbrev Aux (I : Type) := Test I → Shade
abbrev Seam (I : Type) := Tuple I → Aux I → Prop

/-- K is the closure equation before inserting the extra knots.
The summands count every independent extension through the knots. -/
def countAll (K : Seam I) : ℕ :=
  ∑ x, ∑ z, if K x z then ∏ j, (solutions (z j)).card else 0

def testsCorrect (idx : I → Fin 5) (K : Seam I) (P : Tuple I → Prop) :=
  ∀ x z, (∀ j, live (z j)=false) →
    (K x z ↔ P x ∧ ∀ j, move (result idx x j) (z j)=z j)

theorem contribution {idx : I → Fin 5} {K : Seam I} {P : Tuple I → Prop}
    (agree : testsCorrect idx K P) (x : Tuple I) (z : Aux I) :
    ((if K x z then ∏ j, (solutions (z j)).card else 0 : ℕ) : F)=
      if P x then ∏ j, coin (result idx x j) (z j) else 0 := by
  rw [Nat.cast_ite,Nat.cast_zero,Nat.cast_prod]
  simp_rw [selector]
  by_cases h : ∀ j, live (z j)=false
  · have e : (∏ j, if live (z j) then (0:F) else 1)=1 :=
      prod_eq_one fun i _ => ite_eq_right (by simp [h i])
    rw [e]
    simp only [coin,Fintype.prod_boole,ready,h,true_and]
    by_cases a : P x <;> simp [agree x z h,a]
  obtain ⟨j,no⟩ := not_forall.mp h
  have l : live (z j)=true := Bool.eq_true_of_not_eq_false no
  have a : (∏ i, if live (z i) then (0:F) else 1)=0 :=
    prod_eq_zero (mem_univ j) (ite_eq_left l)
  have b : (∏ i, coin (result idx x i) (z i))=0 :=
    prod_eq_zero (mem_univ j) (ite_eq_right (fun t => no t.1))
  rw [a,b];simp

theorem eliminate {idx : I → Fin 5} {K : Seam I} {P : Tuple I → Prop}
    (agree : testsCorrect idx K P) : (countAll K:F)=response idx P := by
  rw [countAll,Nat.cast_sum,response]
  apply sum_congr rfl
  intro x _
  rw [Nat.cast_sum]
  simp_rw [contribution agree]
  by_cases p : P x
  · simp only [ite_eq_left p]
    unfold productWeight
    simp_rw [← single_sum]
    exact (Fintype.prod_sum (κ:=fun _ : Test I => Shade)
      (fun j a => coin (result idx x j) a)).symm
  simp [p]

theorem flat_value (idx : I → Fin 5) (rounds : 10∣Fintype.card (Name I)) :
    response idx Quiet=1 := by
  rw [cardinal]
  have e : (set idx).filter Quiet=univ.filter Quiet := by
    ext x
    simp only [set,mem_filter,mem_univ,true_and]
    exact ⟨And.right,fun q => ⟨quiet_pass idx x q,q⟩⟩
  rw [e];exact background I rounds

theorem signal {idx : I → Fin 5} {K : Seam I} {P : Tuple I → Prop}
    (rounds : 10∣Fintype.card (Name I)) (agree : testsCorrect idx K P)
    (quiet : ∀ x, Quiet x → P x) (good : Prop)
    (ok : ∀ p, P (shifted idx p) ↔ good) :
    (countAll K:F)=if good then 6 else 1 := by
  have no (p : S) : ¬ Quiet (shifted idx p) := by
    rw [Quiet,values]
    exact Frame.nonflat idx p
  have a := lost idx Quiet (fun _ h => h) False (fun p => iff_false_intro (no p))
  rw [flat_value idx rounds,ite_eq_right (not_false)] at a
  have b := lost idx P quiet good ok
  rw [a] at b
  rw [eliminate agree]
  by_cases h : good
  · rw [ite_eq_left h,add_zero] at b
    rw [ite_eq_left h,← b]
    decide +kernel
  rw [ite_eq_right h] at b ⊢
  exact add_right_cancel b.symm

end
end KnotRoundTrip.Next.Universal.Small
