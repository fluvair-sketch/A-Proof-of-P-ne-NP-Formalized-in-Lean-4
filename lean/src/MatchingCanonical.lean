import MatchingQueries
import ReadPanel

/-! Same Boolean matching, now read via its canonical multilinear
extension. One midpoint value counts all edges, distinguishing 2^n from
2^n-1 over any field with nonzero 2. -/
namespace BarrierRoundTrip.Matching
open ExtensionBound (Tree vertex indicator indicator_value indicator_degree multilinear_agree)
open ProjectedDensity (Witness)
open MvPolynomial Finset
open scoped Classical
noncomputable section

variable {n : ℕ} {F : Type} [Field F]

def selected (b : Bool) (z : Witness n) := Finset.univ.filter (active b z)
def canonical (b : Bool) (z : Witness n) : MvPolynomial (Axis n) F :=
  ∑ a ∈ selected b z, indicator (atBit a a z)

theorem card (b : Bool) (z : Witness n) :
    (selected b z).card = if b then 2^n-1 else 2^n := by
  cases b
  · have eq : selected false z = Finset.univ := by ext a;simp [selected,active]
    rw [eq]
    simp [Witness]
  · have eq : selected true z = Finset.univ.erase z := by ext a; simp [selected,active]
    rw [eq,Finset.card_erase_of_mem (Finset.mem_univ _)]
    simp [Witness]

theorem low (b : Bool) (z : Witness n) (j : Axis n) :
    degreeOf j (canonical b z : MvPolynomial (Axis n) F) ≤ 1 := by
  apply (degreeOf_sum_le _ _ _).trans
  exact Finset.sup_le fun _ _ => indicator_degree _ _

theorem point_eq (a u v t z : Witness n) :
    atBit a u v = atBit t t z ↔ u=a ∧ v=z ∧ a=t := by
  constructor
  · intro same
    have first : a=t := funext fun j => congrFun same (.inl (.inl j))
    have second : u=t := funext fun j => congrFun same (.inl (.inr j))
    exact ⟨second.trans first.symm,funext fun j => congrFun same (.inr j),first⟩
  · rintro ⟨rfl,rfl,rfl⟩;rfl

theorem canonical_ok (b : Bool) (z : Witness n) :
    valid b z (canonical b z : MvPolynomial (Axis n) F) := by
  refine ⟨fun j => (low _ _ _).trans (by decide),fun a u v => ?_⟩
  rw [canonical,map_sum]
  by_cases h : edge b z a (u,v)
  · rw [ite_eq_left h]
    obtain ⟨eq1,eq2,hit⟩ := h
    change u=a at eq1
    change v=z at eq2
    subst u;subst v
    rw [Finset.sum_eq_single a]
    · rw [indicator_value,ite_eq_left rfl]
    · exact fun c _ ne => by rw [indicator_value,ite_eq_right (fun e =>
        ne ((point_eq _ _ _ _ _).mp e).2.2.symm)]
    · exact fun no => (no (Finset.mem_filter.mpr ⟨mem_univ _,hit⟩)).elim
  · rw [ite_eq_right h]
    apply sum_eq_zero
    intro t mem
    rw [indicator_value,ite_eq_right]
    intro eq
    obtain ⟨e,g,f⟩ := (point_eq _ _ _ _ _).mp eq
    exact h ⟨e,g,f.symm ▸ (mem_filter.mp mem).2⟩

private theorem half (two : (2:F) ≠ 0) (x : Axis n → Bool) :
    (2:F)^(3*n) * eval (fun _ => (1:F)/2) (indicator x) = 1 := by
  change (2:F)^(3*n) * eval (fun _ => (1:F)/2)
    (∏ j, if x j then X j else 1 + C (-1:F) * X j) = 1
  have pow : (2:F)^(3*n) = ∏ _ : Axis n, (2:F) := by
    simp only [prod_const,Finset.card_univ,Axis,LeftAxis,Fintype.card_sum,Fintype.card_fin]
    rw [show 3*n=n+n+n by omega]
  rw [pow,map_prod,← prod_mul_distrib]
  apply prod_eq_one
  intro j _
  cases x j
  · simp only [Bool.false_eq_true,ite_false,map_add,map_one,map_mul,eval_C,eval_X]
    rw [neg_one_mul,← sub_eq_add_neg,mul_sub,mul_one,mul_div_cancel₀ _ two]
    rw [← one_add_one_eq_two, add_sub_cancel_right]
  · simp only [ite_true,eval_X]
    exact mul_div_cancel₀ 1 two

theorem midpoint (two : (2:F) ≠ 0) (b : Bool) (z : Witness n)
    (P : MvPolynomial (Axis n) F) (ml : ∀ j, degreeOf j P ≤ 1) (ok : valid b z P) :
    (2:F)^(3*n) * eval (fun _ => (1:F)/2) P = ((selected b z).card : F) := by
  have agree (x : Axis n → Bool) :
      eval (vertex x) P = eval (vertex x) (canonical b z) := by
    obtain ⟨a,u,v,rfl⟩ := all_bits x
    rw [ok.2,(canonical_ok b z).2]
  rw [multilinear_agree P _ ml (low b z) agree,canonical,map_sum,mul_sum]
  simp only [half two,Finset.sum_const,nsmul_eq_mul,mul_one]

def tester (n : ℕ) (F : Type) [Field F] : Tree (ReadPanel.Single F) (Axis n) :=
  .ask () (fun _ => (1:F)/2) (fun v => .leaf (decide ((2:F)^(3*n)*v ≠ (2:F)^n)))

def works (R : Tree (ReadPanel.Single F) (Axis n)) :=
  ∀ b z (P : MvPolynomial (Axis n) F), (∀ j, degreeOf j P ≤ 1) → valid b z P →
    (R.run (fun _ => P) = true ↔ hole b z)

theorem one (two : (2:F) ≠ 0) (n : ℕ) : works (tester n F) := by
  intro b z P ml ok
  change decide ((2:F)^(3*n) * eval (fun _ => (1:F)/2) P ≠ (2:F)^n) = true ↔ _
  rw [decide_eq_true_eq,midpoint two b z P ml ok,accepted,card]
  cases b
  · simp
  · have le : 1 ≤ (2:ℕ)^n := Nat.pow_pos (by decide)
    simp [Nat.cast_sub le]

theorem exact_one [Fintype F] (two : (2:F) ≠ 0) (n : ℕ) :
    works (tester n F) ∧ (tester n F).depth = 1 ∧
    ∀ R : Tree (ReadPanel.Single F) (Axis n), works R → 1 ≤ R.depth := by
  refine ⟨one two n,?_,fun R ok => ?_⟩
  · rw [tester,Tree.depth];simp [Tree.depth]
  · cases R with
    | leaf c =>
      let z : Witness n := fun _ => false
      have both (b : Bool) : c = true ↔ b=true :=
        (ok b z _ (low b z) (canonical_ok b z)).trans (accepted b z)
      exact (Bool.false_ne_true ((both false).mp ((both true).mpr rfl))).elim
    | ask => exact Nat.succ_pos _

end
end BarrierRoundTrip.Matching
#print axioms BarrierRoundTrip.Matching.canonical_ok
#print axioms BarrierRoundTrip.Matching.midpoint
#print axioms BarrierRoundTrip.Matching.exact_one
