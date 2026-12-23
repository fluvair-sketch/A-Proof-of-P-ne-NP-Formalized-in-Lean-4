import CCanonical
import WeightedCount

/-! A weighted count for the terminal address language. All weights
are indexed by bit positions. This is a first-moment estimate of the
same kind as VerifierLift.Count, with the different scales m,m². -/
namespace KnotRoundTrip.Next.Shape
open Complexity Complexity.SAT BarrierRoundTrip
open Thread (candidate best Public ports Built)
open Stars (W)
open Shores (payload span)
open VerifierLift.Count (weight antitone nonneg weight_add catalog)
open Finset
open scoped Classical
noncomputable section

def cost (i : ℕ) := 2*(i+1)
def measure (w : W) := ∑ i ∈ zeros w, cost i
def flagged (a : W) :=
  a=List.replicate a.length false ∨
  (a=encode a.length (payload a) ∧ measure (payload a)≤a.length)
def gate (_x a : W) := decide (flagged a)

theorem necessary {x h : W} (win : best x h) : flagged h := by
  unfold flagged
  rw [win.1.1]
  by_cases e : h=Shores.repeated x false
  · exact Or.inl e
  refine Or.inr ⟨(canonical win e).2,?_⟩
  have a : measure (payload h) ≤ 2*charge (payload h) := by
    rw [charge,Finset.mul_sum]
    exact sum_le_sum (fun i _ => by unfold cost;omega)
  have b := bound win e
  unfold span;omega

theorem safe {x y : W} (b : Built x y) : Plain.sound x y (gate x) := by
  intro a m no
  have v := (b.2.1 _).mpr (Thread.allowed.mp m)
  exact (b.2.2 _ v).mpr (fun win => Bool.false_ne_true (no.symm.trans (decide_eq_true (necessary win))))

theorem mass {m : ℕ} (pos : 0<m) (L : ℕ) :
    (∑ i∈range L, weight m (cost i)) ≤ (m:ℝ) := by
  have a := VerifierLift.Count.literal_sum pos L
  change (∑ i : Fin L, 2*weight m (cost i.val)) ≤ (m:ℝ) at a
  rw [← Finset.mul_sum,Fin.sum_univ_eq_sum_range (fun i => weight m (cost i))] at a
  linarith only [a,Nat.cast_nonneg (α:=ℝ) m]

theorem size {L m : ℕ} (pos : 0<m) (budget : L≤m^2) :
    (catalog (range L) cost L).card ≤ 2^(4*m) := by
  let T := catalog (range L) cost L
  let w := fun i => weight m (cost i)
  have product (S : Finset ℕ) : ∏ i∈S, w i=weight m (∑ i∈S, cost i) := by
    induction S using Finset.induction_on with
    | empty => simp [weight]
    | @insert i S hi ih => rw [prod_insert hi,sum_insert hi,ih,weight_add]
  have chargeBound : (T.card:ℝ)*weight m L ≤ Real.exp (m:ℝ) := by
    calc
      _ = ∑ _S∈T, weight m L := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ S∈T, ∏ i∈S, w i := by
        apply sum_le_sum
        intro S h
        rw [product]
        exact antitone (mem_filter.mp h).2
      _ ≤ ∑ S∈(range L).powerset, ∏ i∈S, w i :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          (fun S _ _ => prod_nonneg fun i _ => nonneg m (cost i))
      _ = ∏ i∈range L, (1+w i) := (prod_one_add _).symm
      _ ≤ Real.exp (∑ i∈range L,w i) := Real.prod_one_add_le_exp_sum _ (fun i => nonneg m (cost i))
      _ ≤ _ := Real.exp_le_exp.mpr (mass pos L)
  have mp : (0:ℝ)<m := by exact_mod_cast pos
  have value : weight m (m^2)=Real.exp (-(m:ℝ)) := by
    unfold weight;rw [Nat.cast_pow];congr 1
    rw [div_eq_iff mp.ne'];ring
  have h := (mul_le_mul_of_nonneg_left (antitone (m:=m) budget)
    (Nat.cast_nonneg (α:=ℝ) T.card)).trans chargeBound
  rw [value,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),← Real.exp_add] at h
  have approx : Real.exp 1 ≤ (2:ℝ)^2 :=
    (Real.exp_le_two_add_div_two_sub (by norm_num) (by norm_num)).trans (by norm_num)
  have hi : (T.card:ℝ) ≤ 2^(4*m) := by
    apply h.trans
    rw [show (m:ℝ)+m=((2*m:ℕ):ℝ)*1 by push_cast;ring,Real.exp_nat_mul,
      show 4*m=2*(2*m) by ring,pow_mul (2:ℝ)]
    exact pow_le_pow_left₀ (Real.exp_pos _).le approx _
  exact_mod_cast hi

theorem unique {u v : W} (lengths : u.length=v.length) (same : zeros u=zeros v) :
    u=v := by
  apply List.ext_getElem lengths
  intro i hu hv
  have iff' : i∈zeros u ↔ i∈zeros v := by rw [same]
  have a : i∈zeros u ↔ Assignment.get u i=false :=
    Finset.mem_filter.trans (and_iff_right (Finset.mem_range.mpr hu))
  have b : i∈zeros v ↔ Assignment.get v i=false :=
    Finset.mem_filter.trans (and_iff_right (Finset.mem_range.mpr hv))
  rw [a,b,Assignment.get,Assignment.get,List.getElem?_eq_getElem hu,
    List.getElem?_eq_getElem hv,Option.getD_some,Option.getD_some] at iff'
  exact (by decide : ∀ a b : Bool, (a=false ↔ b=false) → a=b) _ _ iff'

def marked (x : W) := (ports x).filter flagged
def key (a : W) := if a=List.replicate a.length false then none
  else some ((payload a).length,zeros (payload a))

theorem key_inj (x : W) : Set.InjOn key (marked x : Set W) := by
  intro u a v b eq
  obtain ⟨u0,h⟩ := mem_filter.mp a
  obtain ⟨v0,g⟩ := mem_filter.mp b
  have same := (Thread.allowed.mp u0).trans (Thread.allowed.mp v0).symm
  unfold key at eq
  by_cases p : u=List.replicate u.length false
  · rw [ite_eq_left p] at eq
    by_cases q : v=List.replicate v.length false
    · exact p.trans ((congrArg (fun k => List.replicate k false) same).trans q.symm)
    rw [ite_eq_right q] at eq;contradiction
  by_cases q : v=List.replicate v.length false
  · rw [ite_eq_right p,ite_eq_left q] at eq;contradiction
  rw [ite_eq_right p,ite_eq_right q,Option.some.injEq,Prod.mk.injEq] at eq
  have w := unique eq.1 eq.2
  exact (h.resolve_left p).1.trans
    ((congrArg₂ encode same w).trans (g.resolve_left q).1.symm)

theorem card (x : W) {m : ℕ} (p : 0<m) (big : span x≤m^2) :
    (marked x).card ≤ 1+(span x+1)*2^(4*m) := by
  let T := catalog (range (span x)) cost (span x)
  let U := range (span x+1) ×ˢ T
  have sub : (marked x).image key ⊆ insert none (U.image some) := by
    intro k mem
    obtain ⟨a,ma,rfl⟩ := mem_image.mp mem
    obtain ⟨fit,flag⟩ := mem_filter.mp ma
    have l := Thread.allowed.mp fit
    by_cases z : a=List.replicate a.length false
    · rw [key,ite_eq_left z];exact mem_insert_self _ _
    rw [key,ite_eq_right z]
    refine mem_insert_of_mem (mem_image_of_mem _ (mem_product.mpr ⟨?_,?_⟩))
    · have le : (payload a).length≤a.length :=
        (pairFst_length_le (a.drop 1)).trans (by simp)
      exact mem_range.mpr (by omega)
    · have small : zeros (payload a) ⊆ range (span x) := by
        have le := pairFst_length_le (a.drop 1)
        intro i hi
        have hit := (mem_range.mp (mem_filter.mp hi).1)
        unfold payload at hit
        rw [List.length_drop] at le
        exact mem_range.mpr (by omega)
      exact mem_filter.mpr ⟨mem_powerset.mpr small,(flag.resolve_left z).2.trans l.le⟩
  have goal : (marked x).card ≤ U.card+1 := by
    rw [← card_image_of_injOn (key_inj x)]
    exact (card_le_card sub).trans ((card_insert_le _ _).trans
      (Nat.add_le_add_right card_image_le 1))
  rw [show U=range (span x+1) ×ˢ T from rfl,card_product,card_range] at goal
  rw [add_comm 1]
  exact goal.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (size p big)) _)

theorem upper {x y : W} (b : Built x y) {m : ℕ} (pos : 0<m) (big : span x≤m^2) :
    Plain.price x y (gate x) ≤ 3+2*(span x+1)*2^(4*m) := by
  have sub : Plain.discarded x y (gate x) ⊆ marked x := by
    intro a ma
    obtain ⟨v,hit,_⟩ := mem_filter.mp ma
    exact mem_filter.mpr ⟨v,of_decide_eq_true hit⟩
  have h := (card_le_card sub).trans (card _ pos big)
  rw [Plain.amount b,mul_assoc 2 (span x+1)]
  omega

end
end KnotRoundTrip.Next.Shape
