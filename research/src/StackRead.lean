import ReadPanel
import StackExtension

/-!
# Reading one whole projected panel per outer choice

Each slice is a restriction of the single supplied multilinear polynomial.
Its witness table and the order of its six address bits agree with
Stack.addr. There is no oracle for separately chosen slice polynomials.
-/
namespace BarrierRoundTrip.StackRead
open ProjectedDensity (Witness project)
open Weave.OddCube (Filling Corner)
open HiddenPanel (Coords)
open ExtensionBound (Tree vertex)
open ExtensionBound.CountRead (base)
open MvPolynomial Finset
open scoped Classical
noncomputable section
set_option synthInstance.maxSize 2048
variable {m n : ℕ}

section General
variable {K : Type} [Field K]

def Represents (T : Stack.Tables m n) (P : MvPolynomial (Stack.Axes m n) K) : Prop :=
  ∀ (a : Witness m) (i j : Corner) (w : Witness n),
    eval (vertex (Stack.addr (a,j,i,w))) P = if T a i j w then 1 else 0

def Solves (f : Filling) (R : Tree (ReadPanel.Single K) (Stack.Axes m n)) : Prop :=
  ∀ (T : Stack.Tables m n) (P : MvPolynomial (Stack.Axes m n) K),
    (∀ j, degreeOf j P ≤ 1) → Represents T P →
    (R.run (fun _ => P) = true ↔ Stack.accepts f T)

/-- Substitute the chosen m-bit address directly into every monomial. -/
def restrict (a : Witness m) (P : MvPolynomial (Stack.Axes m n) K) :
    MvPolynomial (Coords n) K :=
  ∑ d ∈ P.support, C (P.coeff d * ∏ i : Fin m, (vertex a i : K) ^ d (.inl i)) *
    ∏ j : Coords n, X j ^ d (.inr j)

theorem restrict_eval (a : Witness m) (P : MvPolynomial (Stack.Axes m n) K)
    (x : Coords n → K) : eval x (restrict a P) = eval (Sum.elim (vertex a) x) P := by
  rw [restrict, map_sum, eval_eq' (Sum.elim (vertex a) x) P]
  apply sum_congr rfl
  intro d _
  rw [map_mul,eval_C,map_prod,Fintype.prod_sum_type
    (fun i : Stack.Axes m n => Sum.elim (vertex a) x i ^ d i)]
  simp only [map_pow,eval_X,Sum.elim_inl,Sum.elim_inr,mul_assoc]

theorem restrict_low (a : Witness m) (P : MvPolynomial (Stack.Axes m n) K)
    (low : ∀ j, degreeOf j P ≤ 1) (i : Coords n) : degreeOf i (restrict a P) ≤ 1 := by
  apply (degreeOf_sum_le _ _ _).trans
  apply Finset.sup_le
  intro d mem
  apply (degreeOf_C_mul_le _ _ _).trans
  apply (degreeOf_prod_le _ _ _).trans
  have each (j : Coords n) :
      degreeOf i ((X j : MvPolynomial (Coords n) K) ^ d (.inr j)) ≤ if i=j then 1 else 0 := by
    apply (degreeOf_pow_le _ _ _).trans
    rw [degreeOf_X]
    split
    · rw [mul_one]
      exact (monomial_le_degreeOf _ mem).trans (low _)
    · simp
  exact (sum_le_sum (fun j _ => each j)).trans (by simp)

theorem restrict_ok (T : Stack.Tables m n) (P : MvPolynomial (Stack.Axes m n) K)
    (low : ∀ j, degreeOf j P ≤ 1) (ok : Represents T P) (a : Witness m) :
    HiddenPanel.Extends (T a) (restrict a P) := by
  refine ⟨fun i => (restrict_low a P low i).trans (by decide),fun i j w => ?_⟩
  rw [restrict_eval]
  have eq : Sum.elim (vertex a) (vertex (HiddenPanel.address i j w)) =
      (vertex (Stack.addr (a,j,i,w)) : Stack.Axes m n → K) := by
    funext x
    cases x <;> rfl
  rw [eq]
  exact ok a i j w

end General

section LargePrime
variable {p : ℕ} [Fact (Nat.Prime p)]

def point (n p : ℕ) [Fact (Nat.Prime p)] (a : Witness m) : Stack.Axes m n → ZMod p :=
  Sum.elim (vertex a) (ReadPanel.point n p)

/-- The same coordinate and value recover the complete 8 by 8 projection,
independently of the kernel selected after the query. -/
theorem recover_project (large : base n ^ 64 < p) (T : Stack.Tables m n)
    (P : MvPolynomial (Stack.Axes m n) (ZMod p)) (low : ∀ j, degreeOf j P ≤ 1)
    (ok : Represents T P) (a : Witness m) :
    ReadPanel.recover n p (eval (point n p a) P) = project (T a) := by
  rw [point,← restrict_eval]
  exact ReadPanel.recover_project large (T a) _ (restrict_low a P low) (restrict_ok T P low ok a)

private def scan (n p : ℕ) [Fact (Nat.Prime p)] (f : Filling) :
    List (Witness m) → Tree (ReadPanel.Single (ZMod p)) (Stack.Axes m n)
  | [] => .leaf false
  | a::tail => .ask () (point n p a) fun v =>
      if LocalNatural.total f (ReadPanel.recover n p v) = 1 then .leaf true else scan n p f tail

private theorem depth_bound (f : Filling) (l : List (Witness m)) :
    (scan n p f l).depth ≤ l.length := by
  induction l with
  | nil => exact le_rfl
  | cons a tail ih =>
    rw [scan, Tree.depth, List.length_cons]
    apply Nat.succ_le_succ
    apply Finset.sup_le
    intro v _
    split
    · exact Nat.zero_le _
    · exact ih

private theorem scan_ok (large : base n ^ 64 < p) (T : Stack.Tables m n)
    (P : MvPolynomial (Stack.Axes m n) (ZMod p)) (low : ∀ j, degreeOf j P ≤ 1)
    (ok : Represents T P) (f : Filling) (l : List (Witness m)) :
    (scan n p f l).run (fun _ => P) = true ↔
      ∃ a ∈ l, LocalNatural.total f (project (T a)) = 1 := by
  induction l with
  | nil => simp [scan,Tree.run]
  | cons a tail ih =>
    rw [scan, Tree.run, recover_project large T P low ok]
    by_cases good : LocalNatural.total f (project (T a)) = 1
    · rw [ite_eq_left good, Tree.run]
      exact iff_of_true rfl ⟨a,List.mem_cons_self,good⟩
    · rw [ite_eq_right good,ih,List.exists_mem_cons_iff]
      exact ⟨Or.inr, fun e => e.resolve_left good⟩

theorem upper (m n : ℕ) (large : base n ^ 64 < p) (f : Filling) :
    ∃ R : Tree (ReadPanel.Single (ZMod p)) (Stack.Axes m n),
      Solves f R ∧ R.depth ≤ 2^m := by
  let l := (univ : Finset (Witness m)).toList
  refine ⟨scan n p f l, ?_, (depth_bound f l).trans_eq ?_⟩
  · intro T P low ok
    rw [scan_ok large T P low ok f l]
    simp only [l,mem_toList,mem_univ,true_and,Stack.accepts]
  · simp [l,Witness]

end LargePrime
end
end BarrierRoundTrip.StackRead

#print axioms BarrierRoundTrip.StackRead.restrict_eval
#print axioms BarrierRoundTrip.StackRead.restrict_low
#print axioms BarrierRoundTrip.StackRead.restrict_ok
#print axioms BarrierRoundTrip.StackRead.recover_project
#print axioms BarrierRoundTrip.StackRead.upper
