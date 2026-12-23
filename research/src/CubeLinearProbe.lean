import CubeProbeExact
import Multilinear

/-! Restricting to the unique multilinear extension changes the answer
on this promise. A coordinate in the field other than zero or one
sees every nonempty face, regardless of its location or codimension. -/
namespace KnotRoundTrip.Next.Saturation.Read
open BarrierRoundTrip
open ExtensionBound MvPolynomial Finset
open scoped Classical
noncomputable section
set_option synthInstance.maxSize 2048
variable {I X K : Type} [Field K] [Fintype X]
def agrees (S : Finset X) (a b : X → Bool) := ∀ j∈S, b j=a j
def cylinder (S : Finset X) (a b : X → Bool) := decide (¬agrees S a b)
def factor (a : X → Bool) (j : X) : MvPolynomial X K :=
  if a j then MvPolynomial.X j else 1 + C (-1 : K) * MvPolynomial.X j
def polynomial (S : Finset X) (a : X → Bool) : MvPolynomial X K :=
  1 + C (-1 : K) * ∏ j∈S, factor a j

omit [Fintype X] in
theorem degree (S : Finset X) (a : X → Bool) (i : X) :
    degreeOf i (polynomial S a : MvPolynomial X K) ≤ 1 := by
  classical
  rw [polynomial]
  apply (degreeOf_add_le _ _ _).trans
  refine max_le (by simp) ((degreeOf_C_mul_le _ _ _).trans ((degreeOf_prod_le i _ _).trans ?_))
  have bound (j : X) :
      degreeOf i (factor a j : MvPolynomial X K) ≤ if i=j then 1 else 0 := by
    rw [←degreeOf_X (R:=K)]
    unfold factor
    split
    · exact le_rfl
    · exact (degreeOf_add_le ..).trans (max_le (by simp) (degreeOf_C_mul_le ..))
  exact (sum_le_sum (fun j _ => bound j)).trans (by by_cases h : i∈S <;> simp [h])

omit [Fintype X] in
theorem value (S : Finset X) (a b : X → Bool) :
    eval (vertex b) (polynomial S a : MvPolynomial X K) =
      if cylinder S a b then 1 else 0 := by
  rw [polynomial,map_add,map_one,map_mul,eval_C,map_prod,neg_one_mul,←sub_eq_add_neg]
  by_cases hit : agrees S a b
  · have yes : (∏ j∈S, eval (vertex b) (factor a j : MvPolynomial X K))=1 := by
      apply prod_eq_one
      intro j v
      cases e : a j <;> simp [factor,vertex,e,hit j v]
    rw [yes,sub_self,cylinder,decide_eq_false (not_not.mpr hit)];rfl
  have no : (∏ j∈S, eval (vertex b) (factor a j : MvPolynomial X K))=0 := by
    unfold agrees at hit
    push Not at hit
    obtain ⟨j,m,ne⟩ := hit
    apply prod_eq_zero m
    cases s : a j <;> cases t : b j <;> simp_all [factor,vertex]
  rw [no,sub_zero,cylinder,decide_eq_true hit];rfl

omit [Fintype X] in
theorem away (S : Finset X) (a : X → Bool) (z : K) (n : z≠0) (o : z≠1) :
    eval (fun _ => z) (polynomial S a) ≠ 1 := by
  rw [polynomial,map_add,map_one,map_mul,eval_C,map_prod,neg_one_mul,←sub_eq_add_neg]
  have p : (∏ j∈S, eval (fun _ => z) (factor a j))≠0 := by
    apply prod_ne_zero_iff.mpr
    intro j _
    cases e : a j
    · simp only [factor,e,Bool.false_eq_true,ite_false,map_add,map_one,map_mul,eval_C,eval_X,
        neg_one_mul,←sub_eq_add_neg]
      exact sub_ne_zero.mpr (Ne.symm o)
    simp [factor,e,n]
  exact fun e => p (sub_eq_self.mp e)

def uniqueFit (t : (X → Bool) → Bool) (P : MvPolynomial X K) :=
  (∀ i, degreeOf i P≤1) ∧ ∀ a : X → Bool, eval (vertex a) P=if t a then 1 else 0

def shaped (T : I → (X → Bool) → Bool) :=
  ∀ i, ∃ S a, T i=cylinder S a

private theorem total {Y : Type} (t : Y → Bool) : all t=true ↔ ∀ a, t a=true := by
  unfold all
  exact decide_eq_true_iff

theorem single {T : I → (X → Bool) → Bool} (shape : shaped T)
    {t : (X → Bool) → Bool} (promise : domain T t) {P : MvPolynomial X K}
    (fit : uniqueFit t P) (z : K) (n : z≠0) (o : z≠1) :
    eval (fun _ => z) P=1 ↔ all t=true := by
  rcases promise with rfl|⟨i,rfl⟩
  · have same := multilinear_agree P (1 : MvPolynomial X K) fit.1 (fun _ => by simp)
      (fun a => by rw [fit.2 a,map_one];rfl) (fun _ => z)
    rw [same,map_one]
    exact iff_of_true rfl ((total _).mpr (fun _ => rfl))
  obtain ⟨S,a,e⟩ := shape i
  have point (b : X → Bool) :
      eval (vertex b) P=eval (vertex b) (polynomial S a) := by rw [fit.2 b,value,e]
  have same := multilinear_agree P (polynomial S a) fit.1 (degree S a) point (fun _ => z)
  rw [same]
  refine iff_of_false (away _ _ _ n o) ?_
  intro ok
  have bad : ¬agrees S a a := by
    have u := (total _).mp ok a
    rw [e,cylinder] at u
    exact of_decide_eq_true u
  exact bad (fun _ _ => rfl)

end
end KnotRoundTrip.Next.Saturation.Read
