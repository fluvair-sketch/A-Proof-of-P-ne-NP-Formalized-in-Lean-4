import LDegree
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.MonoidAlgebra.Basic

/-! Certify both extreme Laurent coefficients, not just the formal
degree of a symmetric expression. Integer coefficients everywhere. -/
namespace KnotRoundTrip.Next.JointLink.Laurent
open Polynomial
noncomputable section
abbrev Terms := AddMonoidAlgebra ℤ ℤ
def letter (i : ℤ) : Terms := AddMonoidAlgebra.single i 1
def z : Terms := letter 1+letter (-1)-2
def base : ℤ →+* Terms := AddMonoidAlgebra.singleZeroRingHom
def apply : Z →+* Terms := eval₂RingHom base z

theorem inv : letter 1*letter (-1)=1 := by
  simp [letter,AddMonoidAlgebra.single_mul_single,AddMonoidAlgebra.one_def]

theorem product (a : Terms) (i : ℤ) :
    (z*a).coeff i=a.coeff (i-1)+a.coeff (i+1)-(a.coeff i+a.coeff i) := by
  rw [z,sub_mul,add_mul,two_mul]
  simp only [letter,AddMonoidAlgebra.coeff_sub,AddMonoidAlgebra.coeff_add,Finsupp.sub_apply,
    Finsupp.add_apply,AddMonoidAlgebra.coeff_single_mul_apply,one_mul,neg_neg]
  rw [show -(1:ℤ)+i=i-1 by omega,add_comm (1:ℤ)]

theorem range (n : ℕ) :
    (∀ i : ℤ, (i< -(n:ℤ) ∨ (n:ℤ) < i) → (z^n).coeff i=0) ∧
    (z^n).coeff n=1 ∧ (z^n).coeff (-(n:ℤ))=1 := by
  induction n with
  | zero =>
    simp only [pow_zero,Nat.cast_zero,neg_zero,AddMonoidAlgebra.one_def,
      AddMonoidAlgebra.coeff_single,Finsupp.single_apply]
    refine ⟨fun i h => ite_eq_right (by omega),by simp,by simp⟩
  | succ n ih =>
    obtain ⟨g,r,l⟩ := ih
    rw [pow_succ',Nat.cast_succ]
    refine ⟨fun i h => ?_,?_,?_⟩
    · rw [product,g (i-1) (by omega),g (i+1) (by omega),g i (by omega)];decide
    · rw [product,add_sub_cancel_right,r,g _ (by omega),g _ (by omega)];decide
    rw [product,g _ (by omega),show -((n:ℤ)+1)+1= -(n:ℤ) by omega,l,g _ (by omega)];decide

def pick (i : ℤ) : Terms →+ ℤ where
  toFun a := a.coeff i
  map_zero' := rfl
  map_add' := fun _ _ => rfl

theorem expression (p : Z) (i : ℤ) :
    (apply p).coeff i=∑ n∈Finset.range (p.natDegree+1), p.coeff n*(z^n).coeff i := by
  change pick i (p.eval₂ base z)=_
  rw [eval₂_eq_sum_range,map_sum]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  change (AddMonoidAlgebra.single (0:ℤ) (p.coeff n)*z^n).coeff i=_
  rw [AddMonoidAlgebra.coeff_single_mul_apply,neg_zero,zero_add]

theorem outside (p : Z) (i : ℤ)
    (lo : i< -(p.natDegree:ℤ) ∨ (p.natDegree:ℤ) < i) :
    (apply p).coeff i=0 := by
  rw [expression]
  refine Finset.sum_eq_zero (fun n h => ?_)
  have l := Finset.mem_range.mp h
  rw [(range n).1 _ (by omega),mul_zero]

theorem endpoint (p : Z) (i : ℤ) (e : i=p.natDegree ∨ i= -(p.natDegree:ℤ)) :
    (apply p).coeff i=p.leadingCoeff := by
  rw [expression,Finset.sum_eq_single_of_mem p.natDegree
    (Finset.mem_range.mpr (Nat.lt_succ_self _))]
  · have t : (z^p.natDegree).coeff i=1 := by
      rcases e with rfl|rfl
      · exact (range _).2.1
      exact (range _).2.2
    rw [t,mul_one,leadingCoeff]
  intro n h ne
  have l := Finset.mem_range.mp h
  rw [(range n).1 _ (by omega),mul_zero]

def Covers (p : Terms) (n : ℕ) :=
  p.coeff n≠0 ∧ p.coeff (-(n:ℤ))≠0 ∧
    ∀ i : ℤ, p.coeff i≠0 → -(n:ℤ) ≤ i ∧ i≤n

theorem actual {p : Z} (ne : p≠0) : Covers (apply p) p.natDegree := by
  have n := leadingCoeff_ne_zero.mpr ne
  refine ⟨(endpoint _ _ (Or.inl rfl)).trans_ne n,(endpoint _ _ (Or.inr rfl)).trans_ne n,
    fun i h => ?_⟩
  have u := mt (outside p i) h
  omega

end
end KnotRoundTrip.Next.JointLink.Laurent
