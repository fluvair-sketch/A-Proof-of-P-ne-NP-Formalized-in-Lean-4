import LPower
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.Eval.Defs

/-! Full degree, with no finite-cutoff extrapolation. The specialization
X=q+q⁻¹-2 takes any nonzero polynomial of degree d to a Laurent
polynomial with extreme exponents ±d and equal leading coefficients. -/
namespace KnotRoundTrip.Next.JointLink
open Polynomial
noncomputable section
abbrev Z := Polynomial ℤ
def chart (m r : ℕ) : Z := polynomial X m r

theorem linear (a : ℕ) : natDegree ((X : Z)+(a:Z))=1 := by
  rw [natDegree_add_eq_left_of_natDegree_lt (by simp),natDegree_X]

theorem nz {p : Z} (h : 0<natDegree p) : p≠0 := by
  intro e;rw [e,natDegree_zero] at h;contradiction

theorem sequence (m : ℕ) :
    (seq (X : Z) (m+1)).natDegree=m ∧ seq (X : Z) (m+1)≠0 ∧
    (seq (X : Z) m).natDegree≤m := by
  induction m with
  | zero => simp [seq]
  | succ m ih =>
    obtain ⟨d,h,l⟩ := ih
    have one : natDegree ((X : Z)+2)=1 := by simpa using (linear 2)
    have deg : natDegree ((X+2)*seq (X : Z) (m+1))=m+1 := by
      rw [natDegree_mul (nz (by rw [one];decide)) h,one,d,add_comm]
    have lift : natDegree (seq (X : Z) (m+2))=m+1 := by
      rw [seq,natDegree_sub_eq_left_of_natDegree_lt (by omega),deg]
    exact ⟨lift,nz (by rw [lift];omega),by omega⟩

theorem seed_degree (r : ℕ) : (seed (X : Z) r).natDegree=3*2^r := by
  have three : natDegree ((X : Z)+3)=1 := by simpa using (linear 3)
  have four : natDegree ((X : Z)+4)=1 := by simpa using (linear 4)
  induction r with
  | zero =>
    rw [seed,natDegree_neg,natDegree_mul (pow_ne_zero _ X_ne_zero)
      (nz (by rw [three];decide)),natDegree_pow,natDegree_X,three];decide
  | succ r ih =>
    have h : natDegree ((X : Z)*(X+4))=2 := by
      rw [natDegree_mul X_ne_zero (nz (by rw [four];decide)),natDegree_X,four]
    have p := Nat.two_pow_pos r
    have l : natDegree (seed (X : Z) r-X*(X+4))=3*2^r := by
      rw [natDegree_sub_eq_left_of_natDegree_lt (by omega),ih]
    rw [seed,natDegree_mul (nz (by omega)) (nz (by omega)),ih,l,pow_succ]
    omega

theorem degree (m r : ℕ) : (chart (m+1) r).natDegree=2*m+3*2^r := by
  obtain ⟨d,k,_⟩ := sequence m
  have l := seed_degree r
  have p := Nat.two_pow_pos r
  have t : natDegree ((X : Z)+4)=1 := by simpa using (linear 4)
  have q : natDegree ((seq (X : Z) (m+1))^2*seed X r)=2*m+3*2^r := by
    rw [natDegree_mul (pow_ne_zero _ k) (nz (by omega)),natDegree_pow,d,l]
  rw [chart,polynomial,natDegree_add_eq_right_of_natDegree_lt (by omega),q]

def breadth (m r : ℕ) := 2*(chart m r).natDegree
theorem width (m r : ℕ) : breadth (m+1) r=4*m+6*2^r := by
  rw [breadth,degree];ring
theorem hinge (m : ℕ) : breadth m 0=2*(1+2*m) := by
  cases m with
  | zero =>
    have t : natDegree ((X : Z)+4)=1 := by simpa using (linear 4)
    simp [breadth,chart,polynomial,seq,t]
  | succ m => rw [width,pow_zero];omega

theorem clean (m r : ℕ) : chart m r=(X : Z)+4 ↔ m=0 := by
  cases m with
  | zero => simp [chart,polynomial,seq]
  | succ m =>
    have d := degree m r
    have t : natDegree ((X : Z)+4)=1 := by simpa using (linear 4)
    have p := Nat.two_pow_pos r
    exact iff_of_false (fun e => by rw [e,t] at d;omega) (Nat.succ_ne_zero _)

end
end KnotRoundTrip.Next.JointLink
