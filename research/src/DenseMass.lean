import DensePublic
import ClauseCount

/-! Information across one clause-aligned cut. A whole clause can be
deduplicated before the conjunction is deduplicated. Two nested product
identities control ALL clause lengths in the actual unary encoding. -/
namespace KnotRoundTrip.Next.Dense
open Complexity Complexity.SAT BarrierRoundTrip Finset
open VerifierLift.Count (Token literal weight nonneg antitone catalog literal_sum weight_add)
open scoped Classical
noncomputable section

namespace Inventory
def toll (l : Lit) := 2*(l.var+1)
def alphabet (L : ℕ) := (univ : Finset (Token L)).image literal
def rowCost (c : Finset Lit) := ∑ l∈c,toll l
def profiles (L : ℕ) := catalog (alphabet L).powerset rowCost L

theorem product {A : Type} (U : Finset A) (cost : A → ℕ) (m : ℕ) :
    (∑ S ∈ U.powerset, weight m (∑ i∈S, cost i)) ≤
    Real.exp (∑ i∈U, weight m (cost i)) := by
  let w := fun i => weight m (cost i)
  have term (S : Finset A) : weight m (∑ i∈S,cost i) = ∏ i∈S,w i := by
    induction S using Finset.induction_on with
    | empty => simp [weight]
    | @insert i S hi ih => rw [prod_insert hi,sum_insert hi,weight_add,ih]
  simp_rw [term]
  rw [←prod_one_add]
  exact Real.prod_one_add_le_exp_sum U fun i => nonneg m (cost i)

theorem letters {m : ℕ} (p : 0<m) (L : ℕ) :
    (∑ l∈alphabet L, weight m (toll l)) ≤ m := by
  have inject : Function.Injective (@literal L) := by
    rintro ⟨i,a⟩ ⟨j,b⟩ h;simpa [literal,Fin.ext_iff,and_comm] using h
  rw [alphabet,sum_image inject.injOn,Fintype.sum_prod_type]
  simpa only [Fintype.sum_bool,toll,literal,←two_mul] using literal_sum p (L+1)

theorem bound {m r L : ℕ} (pos : 0<m) (budget : L ≤ m*r) (space : 2^(2*m)≤r) :
    (profiles L).card ≤ 2^(4*r) := by
  have approx : Real.exp 1 ≤ (2:ℝ)^2 :=
    (Real.exp_le_two_add_div_two_sub (by norm_num) (by norm_num)).trans (by norm_num)
  have estimate (t : ℕ) : Real.exp t≤(2:ℝ)^(2*t) := by
    rw [show (t:ℝ)=(t:ℝ)*1 by ring,Real.exp_nat_mul,pow_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le approx _
  let U := (alphabet L).powerset
  have row : (∑ c∈U,weight m (rowCost c))≤r := by
    refine (product (alphabet L) toll m).trans ((Real.exp_le_exp.mpr (letters pos _)).trans
      ((estimate m).trans ?_))
    exact_mod_cast space
  have h : ((profiles L).card:ℝ)*weight m L ≤ Real.exp r := by
    calc
      _ = ∑ _S∈profiles L, weight m L := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ S∈profiles L, weight m (∑ c∈S,rowCost c) :=
        sum_le_sum fun _ g => antitone (mem_filter.mp g).2
      _ ≤ ∑ S∈U.powerset, weight m (∑ c∈S,rowCost c) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => nonneg _ _)
      _ ≤ _ := (product U rowCost m).trans (Real.exp_le_exp.mpr row)
  have m' : (0:ℝ)<m := by exact_mod_cast pos
  have e : weight m (m*r)=Real.exp (-(r:ℝ)) := by
    unfold weight;rw [Nat.cast_mul];congr 1;rw [div_eq_iff m'.ne'];ring
  have up := (mul_le_mul_of_nonneg_left (antitone (m:=m) budget)
    (Nat.cast_nonneg (α:=ℝ) (profiles L).card)).trans h
  rw [e,Real.exp_neg,←div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),←Real.exp_add] at up
  have final : ((profiles L).card:ℝ) ≤ (2:ℝ)^(4*r) := by
    refine up.trans ?_
    rw [show (r:ℝ)+r=((2*r:ℕ):ℝ) by push_cast;ring,show 4*r=2*(2*r) by ring]
    exact estimate (2*r)
  exact_mod_cast final

end Inventory
end
end KnotRoundTrip.Next.Dense
