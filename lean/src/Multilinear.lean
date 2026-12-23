import ExtensionTree
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring

/-!
# A matching control for the promised K15 slot problem

Individual degree one is qualitatively different from individual degree
two. Over the field with 19 elements the tag of a singleton Boolean input
is determined by one value of its multilinear extension. Multiple marked
Boolean addresses are outside this promise.
-/
namespace BarrierRoundTrip.ExtensionBound
open MvPolynomial Finset
open scoped Classical
noncomputable section

section UniqueValues
variable {σ K : Type} [Fintype σ] [Field K]

/-- The value is affine in one argument whenever its individual degree
is at most one, even when degrees in other variables are unrestricted. -/
private theorem affine_eval (p : MvPolynomial σ K) (i : σ) (low : degreeOf i p ≤ 1)
    (x : σ → K) :
    eval x p = (1 - x i) * eval (Function.update x i 0) p +
      x i * eval (Function.update x i 1) p := by
  rw [eval_eq',eval_eq',eval_eq',mul_sum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro d mem
  have exponent := (monomial_le_degreeOf i mem).trans low
  have part (t : K) :
      (∏ j, (Function.update x i t j) ^ d j) =
        t ^ d i * ∏ j ∈ univ.erase i, x j ^ d j := by
    rw [← mul_prod_erase _ _ (mem_univ i), Function.update_self]
    congr 1
    apply prod_congr rfl
    intro j h
    rw [Function.update_of_ne (mem_erase.mp h).1]
  rw [part, part, ← mul_prod_erase univ (fun j => x j ^ d j) (mem_univ i)]
  rcases (show d i=0 ∨ d i=1 by omega) with h|h <;> rw [h] <;> ring

theorem multilinear_agree (p q : MvPolynomial σ K)
    (hp : ∀ i, degreeOf i p ≤ 1) (hq : ∀ i, degreeOf i q ≤ 1)
    (v : ∀ a : σ → Bool, eval (vertex a) p = eval (vertex a) q)
    (x : σ → K) : eval x p = eval x q := by
  suffices ∀ (S : Finset σ) (y : σ → K), (∀ j ∉ S, y j = 0 ∨ y j = 1) →
      eval y p = eval y q by
    exact this univ x (by simp)
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro y endpt
    have eq : vertex (fun j => decide (y j = 1)) = y := by
      funext j
      rcases endpt j (notMem_empty _) with z|z <;> simp [vertex,z]
    rw [← eq]
    exact v _
  | @insert i S _ ih =>
    intro y endpt
    have ends (t : K) (ht : t=0 ∨ t=1) :
        eval (Function.update y i t) p = eval (Function.update y i t) q := by
      apply ih
      intro j out
      by_cases ji : j=i
      · subst j
        rw [Function.update_self]
        exact ht
      · rw [Function.update_of_ne ji]
        exact endpt j (by simp [ji,out])
    rw [affine_eval p i (hp i),affine_eval q i (hq i),ends 0 (Or.inl rfl),ends 1 (Or.inr rfl)]

end UniqueValues

namespace OneRead

local instance : Fact (Nat.Prime 19) := ⟨by decide⟩
abbrev F := ZMod 19

/-- The tail entries are 1/2. The first three entries have ratios
z/(1-z) equal to 2, 4 and 16, so that the eight possible slots have
distinct normalized readings. -/
def probe (n : ℕ) : Axis n → F
  | none => 7
  | some none => 16
  | some (some none) => 11
  | some (some (some _)) => 10

private def weight (z : F) (b : Bool) := if b then z else 1 + (-1 : F) * z
def code (a : Bool × Bool × Bool) : F :=
  weight 7 a.1 * (weight 16 a.2.1 * weight 11 a.2.2)

def classify (t : F) : Bool := decide (t=2 ∨ t=8 ∨ t=5)

theorem code_inj : Function.Injective code := by
  have eq : ∀ a b, code a = code b → a=b := by decide +kernel
  exact fun _ _ => eq _ _

theorem read_code (a : Bool × Bool × Bool) : classify (code a) = tag a := by
  rcases a with ⟨x,y,z⟩
  cases x <;> cases y <;> cases z <;> decide

theorem at_probe {n : ℕ} (a : Axis n → Bool) :
    eval (probe n) (indicator a) = code (slot a) * (10 : F)^n := by
  have exp : eval (probe n) (indicator a) = ∏ j, weight (probe n j) (a j) := by
    change eval (probe n) (∏ j, if a j then X j else 1 + C (-1 : F) * X j) = _
    rw [map_prod]
    apply prod_congr rfl
    intro j _
    cases a j <;> simp [weight]
  have half (b : Bool) : weight 10 b = 10 := by cases b <;> decide
  rw [exp,Fintype.prod_option,Fintype.prod_option,Fintype.prod_option]
  simp only [probe,half,prod_const,card_univ,Fintype.card_fin,code,slot,mul_assoc]

theorem single_read {n : ℕ} (a : Axis n → Bool) (P : MvPolynomial (Axis n) F)
    (low : ∀ i, degreeOf i P ≤ 1) (valid : Spike a P) :
    classify ((2 : F)^n * eval (probe n) P) = tag (slot a) := by
  have agrees := multilinear_agree P (indicator a) low (indicator_degree _)
    (fun b => (valid.2 b).trans (indicator_value a b).symm) (probe n)
  rw [agrees,at_probe,mul_left_comm,← mul_pow,show (2:F)*10=1 by decide,one_pow,mul_one]
  exact read_code _

abbrev Single := fun _ : Unit => F

def reader (n : ℕ) : Tree Single (Axis n) :=
  .ask () (probe n) fun t => .leaf (classify ((2:F)^n * t))

def works {n : ℕ} (R : Tree Single (Axis n)) :=
  ∀ (a : Axis n → Bool) (P : MvPolynomial (Axis n) F),
    (∀ i, degreeOf i P ≤ 1) → Spike a P → R.run (fun _ => P) = tag (slot a)

theorem reader_correct (n : ℕ) : works (reader n) := by
  intro a P low ok
  exact single_read a P low ok

theorem depth_one (n : ℕ) : (reader n).depth = 1 := by
  rw [reader,Tree.depth]
  simp [Tree.depth]

theorem depth_pos {n : ℕ} (R : Tree Single (Axis n)) (ok : works R) : 0 < R.depth := by
  cases R with
  | leaf b =>
    have hit (a : Axis n → Bool) : b = tag (slot a) :=
      ok a (indicator a) (indicator_degree _)
        ⟨fun i => (indicator_degree _ i).trans (by decide), fun y => indicator_value _ _⟩
    have zero : b = false := hit (fun _ => false)
    have one : b = true := hit (fun | none => true | some _ => false)
    exact (Bool.false_ne_true (zero.symm.trans one)).elim
  | ask i x next => exact Nat.succ_pos _

end OneRead
end
end BarrierRoundTrip.ExtensionBound

#print axioms BarrierRoundTrip.ExtensionBound.multilinear_agree
#print axioms BarrierRoundTrip.ExtensionBound.OneRead.code_inj
#print axioms BarrierRoundTrip.ExtensionBound.OneRead.single_read
