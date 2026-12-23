import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pigeonhole

/-!
# The K15 tag in the algebraic query model

The unknown Boolean table has exactly one marked address. Each query
specifies a finite field and a point. All field extensions agree on the
Boolean cube. Correctness is required for every extension of individual
degree at most two. This is a local query bound, not an unrelativized
time lower bound.

The finite-field interpolation argument is a specialization of Aaronson
and Wigderson, "Algebrization", Lemmas 4.3 and 4.5. Counting response
vectors replaces the dimension calculation.
-/
namespace BarrierRoundTrip.ExtensionBound
open MvPolynomial Finset
open scoped Classical
noncomputable section

section Interpolation
variable {σ K : Type} [Fintype σ] [Field K]

def vertex (b : σ → Bool) : σ → K := fun i => if b i then 1 else 0

private def factor (b : σ → Bool) (j : σ) : MvPolynomial σ K :=
  if b j then X j else 1 + C (-1 : K) * X j

def indicator (b : σ → Bool) : MvPolynomial σ K :=
  ∏ i, factor b i

theorem indicator_value (a b : σ → Bool) :
    eval (vertex b) (indicator a : MvPolynomial σ K) = if b=a then 1 else 0 := by
  rw [indicator, map_prod]
  split
  · next e =>
      subst b
      apply prod_eq_one
      intro j _
      cases e : a j <;> simp [factor, vertex, e]
  · next e =>
      obtain ⟨j,ne⟩ : ∃ j, b j ≠ a j := by
        by_contra! h
        exact e (funext h)
      apply prod_eq_zero (mem_univ j)
      cases ea : a j <;> cases eb : b j <;> simp_all [factor,vertex]

theorem indicator_degree (b : σ → Bool) (i : σ) :
    degreeOf i (indicator b : MvPolynomial σ K) ≤ 1 := by
  apply (degreeOf_prod_le i _ _).trans
  have bound (j : σ) :
      degreeOf i (factor b j : MvPolynomial σ K) ≤ if i=j then 1 else 0 := by
    rw [← degreeOf_X (R:=K)]
    unfold factor
    split
    · exact le_rfl
    · apply (degreeOf_add_le _ _ _).trans
      exact max_le (by simp) (degreeOf_C_mul_le _ _ _)
  exact (sum_le_sum (fun j _ => bound j)).trans (by simp)

private def interpolate (D : Finset (σ → Bool)) (a : ↥D → K) : MvPolynomial σ K :=
  ∑ i, C (a i) * indicator i.val

private theorem interpolate_value (D : Finset (σ → Bool)) (a : ↥D → K) (i : ↥D) :
    eval (vertex i.val) (interpolate D a) = a i := by
  rw [interpolate, map_sum, sum_eq_single i]
  · simp [indicator_value]
  · intro j _ ne
    have diff : i.val ≠ j.val := fun h => ne (Subtype.ext h.symm)
    simp [indicator_value,diff]
  · simp

private theorem interpolate_degree (D : Finset (σ → Bool)) (a : ↥D → K) (i : σ) :
    degreeOf i (interpolate D a) ≤ 1 := by
  apply (degreeOf_sum_le i _ _).trans
  exact Finset.sup_le fun j _ => (degreeOf_C_mul_le _ _ _).trans (indicator_degree _ _)

def Spike (b : σ → Bool) (P : MvPolynomial σ K) : Prop :=
  (∀ i, degreeOf i P ≤ 2) ∧
  ∀ a : σ → Bool, eval (vertex a) P = if a=b then 1 else 0

def Hidden (Q : Finset (σ → K)) (b : σ → Bool) : Prop :=
  ∃ P : MvPolynomial σ K, Spike b P ∧ ∀ x ∈ Q, eval x P = 0

private theorem hidden_of_collision (Q : Finset (σ → K)) (D : Finset (σ → Bool))
    (a b : ↥D → K) (i : ↥D) (ne : a i ≠ b i)
    (agree : ∀ x ∈ Q, eval x (interpolate D a) = eval x (interpolate D b)) :
    Hidden Q i.val := by
  let M := interpolate D a + C (-1 : K) * interpolate D b
  have at_i : eval (vertex i.val) M = a i - b i := by
    simp [M,interpolate_value,sub_eq_add_neg]
  have low (j : σ) : degreeOf j M ≤ 1 :=
    (degreeOf_add_le _ _ _).trans (max_le (interpolate_degree _ _ _)
      ((degreeOf_C_mul_le _ _ _).trans (interpolate_degree _ _ _)))
  let P := (C ((a i - b i)⁻¹) * M) * indicator i.val
  refine ⟨P,⟨fun j => ?_,fun v => ?_⟩,fun x hx => ?_⟩
  · exact (degreeOf_mul_le _ _ _).trans
      (Nat.add_le_add ((degreeOf_C_mul_le _ _ _).trans (low j)) (indicator_degree _ _))
  · simp only [P,map_mul,eval_C,indicator_value]
    by_cases eq : v = i.val
    · subst v
      simp [at_i,inv_mul_cancel₀ (sub_ne_zero.mpr ne)]
    · simp [eq]
  · have zero : eval x M = 0 := by simp [M,agree x hx]
    simp [P,zero]

def blocked (Q : Finset (σ → K)) : Finset (σ → Bool) :=
  univ.filter (fun b => ¬Hidden Q b)

theorem blocked_le [Fintype K] (Q : Finset (σ → K)) : (blocked Q).card ≤ Q.card := by
  by_contra! many
  let D := blocked Q
  let readings : (↥D → K) → (↥Q → K) := fun a x => eval x.val (interpolate D a)
  have size : Fintype.card (↥Q → K) < Fintype.card (↥D → K) := by
    rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_coe,Fintype.card_coe]
    exact Nat.pow_lt_pow_right Fintype.one_lt_card many
  obtain ⟨a,b,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt readings size
  obtain ⟨i,diff⟩ : ∃ i, a i ≠ b i := by
    by_contra! h
    exact ne (funext h)
  exact (mem_filter.mp i.property).2
    (hidden_of_collision Q D a b i diff fun x hx => congrFun eq ⟨x,hx⟩)

end Interpolation

/-- Queries from different fields are tagged. There is no finiteness
requirement on the family of available finite fields. -/
abbrev Probe {ι : Type*} (K : ι → Type) (σ : Type) := Σ i, σ → K i

section ManyFields
variable {ι : Type*} {K : ι → Type} [∀ i, Field (K i)] [∀ i, Fintype (K i)]
    {σ : Type} [Fintype σ]

private def slice (Q : Finset (Probe K σ)) (i : ι) : Finset (σ → K i) :=
  univ.filter fun x => (⟨i,x⟩ : Probe K σ) ∈ Q

def forbidden (Q : Finset (Probe K σ)) : Finset (σ → Bool) :=
  (Q.image Sigma.fst).biUnion fun i => blocked (slice Q i)

theorem forbidden_le (Q : Finset (Probe K σ)) : (forbidden Q).card ≤ Q.card := by
  unfold forbidden
  apply card_biUnion_le.trans
  apply (sum_le_sum (fun i _ => blocked_le (slice Q i))).trans
  rw [← Finset.card_sigma]
  apply Finset.card_le_card
  rintro ⟨i,x⟩ hx
  exact (mem_filter.mp (mem_sigma.mp hx).2).2

theorem hide {Q : Finset (Probe K σ)} {a : σ → Bool} (free : a ∉ forbidden Q) :
    ∃ P : ∀ i, MvPolynomial σ (K i),
      (∀ i, Spike a (P i)) ∧ ∀ x ∈ Q, eval x.2 (P x.1) = 0 := by
  have each (i : ι) : Hidden (slice Q i) a := by
    by_cases active : i ∈ Q.image Sigma.fst
    · by_contra no
      exact free (mem_biUnion.mpr ⟨i,active,mem_filter.mpr ⟨mem_univ _,no⟩⟩)
    · refine ⟨indicator a,⟨fun j => (indicator_degree _ _).trans (by decide),
        fun b => indicator_value _ _⟩,fun x mem => ?_⟩
      exact (active (mem_image.mpr ⟨⟨i,x⟩,(mem_filter.mp mem).2,rfl⟩)).elim
  choose P spike silent using each
  exact ⟨P,spike,fun x hx => silent x.1 x.2 (mem_filter.mpr ⟨mem_univ _,hx⟩)⟩

theorem hidden_word {n : ℕ} (Q : Finset (Probe K (Fin n))) (small : Q.card < 2^n) :
    ∃ (a : Fin n → Bool) (P : ∀ i, MvPolynomial (Fin n) (K i)),
      (∀ i, Spike a (P i)) ∧ ∀ x ∈ Q, eval x.2 (P x.1) = 0 := by
  have h : (forbidden Q).card < (univ : Finset (Fin n → Bool)).card := by
    rw [card_univ,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
    exact lt_of_le_of_lt (forbidden_le _) small
  obtain ⟨a,_,free⟩ := exists_mem_notMem_of_card_lt_card h
  exact ⟨a, hide free⟩
end ManyFields

/-- This is the three-bit address convention of K15Code.f, where
name (a,b,c) is (a,b,b XOR c). -/
def tag (v : Bool × Bool × Bool) : Bool :=
  v == (false,false,true) || v == (false,true,true) || v == (true,false,false)

abbrev Axis (n : ℕ) := Option (Option (Option (Fin n)))
def slot {n : ℕ} (a : Axis n → Bool) : Bool × Bool × Bool :=
  (a none, a (some none), a (some (some none)))

private abbrev Bucket (b : Bool) := {v : Bool × Bool × Bool // tag v = b}

private theorem bucket_size (b : Bool) :
    Fintype.card (Bucket b) = if b then 3 else 5 := by cases b <;> decide

private def address {n : ℕ} {b : Bool} (p : Bucket b × (Fin n → Bool)) : Axis n → Bool
  | none => p.1.val.1
  | some none => p.1.val.2.1
  | some (some none) => p.1.val.2.2
  | some (some (some j)) => p.2 j

private theorem address_inj {n : ℕ} {b : Bool} : Function.Injective (address (n:=n) (b:=b)) := by
  intro p q e
  refine Prod.ext (Subtype.ext ?_) ?_
  · exact congrArg slot e
  · exact funext fun j => congrFun e (some (some (some j)))

section Decision
variable {ι : Type*} {K : ι → Type} [∀ i, Field (K i)] [∀ i, Fintype (K i)] {n : ℕ}

/-- Either answer can be forced without changing the all-zero answers to
the chosen queries. The exceptional Boolean address is shared by all fields. -/
theorem hidden_tag (Q : Finset (Probe K (Axis n))) (small : Q.card < 3 * 2^n) (b : Bool) :
    ∃ (a : Axis n → Bool) (P : ∀ i, MvPolynomial (Axis n) (K i)),
      tag (slot a) = b ∧ (∀ i, Spike a (P i)) ∧ ∀ x ∈ Q, eval x.2 (P x.1) = 0 := by
  have enough : 3 * 2^n ≤ Fintype.card (Bucket b × (Fin n → Bool)) := by
    rw [Fintype.card_prod,bucket_size,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
    exact Nat.mul_le_mul_right _ (by cases b <;> decide)
  obtain ⟨p,free⟩ : ∃ p : Bucket b × (Fin n → Bool), address p ∉ forbidden Q := by
    by_contra! trapped
    let embed : Bucket b × (Fin n → Bool) → ↥(forbidden Q) := fun p => ⟨_,trapped p⟩
    have le := Fintype.card_le_of_injective embed (fun _ _ e => address_inj (congrArg Subtype.val e))
    rw [Fintype.card_coe] at le
    exact Nat.not_lt_of_ge (enough.trans (le.trans (forbidden_le Q))) small
  obtain ⟨P,valid,zero⟩ := hide free
  exact ⟨address p,P,p.1.property,valid,zero⟩

end Decision
end
end BarrierRoundTrip.ExtensionBound

#print axioms BarrierRoundTrip.ExtensionBound.blocked_le
#print axioms BarrierRoundTrip.ExtensionBound.hidden_word
#print axioms BarrierRoundTrip.ExtensionBound.hidden_tag
