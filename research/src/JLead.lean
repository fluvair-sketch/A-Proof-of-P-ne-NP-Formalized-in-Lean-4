import Mathlib.Algebra.Algebra.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Group
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! Formal leading-term arithmetic for the Jones calculation.
Think R=Q[[h]], A the algebra of weight-preserving matrices over R,
B its specialization at h=0. No convergence hypotheses are needed.
The coefficient is defined by an exact factorization. -/
namespace KnotRoundTrip.Next.Jones
variable {R A B : Type} [CommRing R] [Ring A] [Algebra R A] [Ring B]
def word (x y : Aˣ) := x*y*x⁻¹*y⁻¹
def lie (x y : B) := x*y-y*x

structure Point (R A B : Type) [CommRing R] [Ring A] [Algebra R A] [Ring B] where
  t : R
  at0 : A →+* B
  drop : ∀ a : A, at0 (t • a)=0

variable (p : Point R A B)
def lead (n : ℕ) (x : Aˣ) (v : B) :=
  ∃ a : A, (x:A)=1+p.t^n • a ∧ p.at0 a=v
variable {p} {x y : Aˣ} {n m : ℕ} {u v : B}

theorem constant (a : lead p n x u) (pos : 0<n) : p.at0 (x:A)=1 := by
  obtain ⟨q,e,_⟩ := a
  obtain ⟨k,rfl⟩ : ∃ k,n=k+1 := ⟨n-1,by omega⟩
  rw [e,pow_succ',mul_smul,map_add,p.drop,map_one,add_zero]

theorem inverse (a : lead p n x u) (pos : 0<n) : p.at0 ((x⁻¹:Aˣ):A)=1 := by
  have h := congrArg p.at0 (show (x:A)*↑x⁻¹=1 from x.mul_inv)
  rwa [map_mul,constant a pos,one_mul,map_one] at h

theorem step (a : lead p n x u) (b : lead p m y v) (hn : 0<n) (hm : 0<m) :
    lead p (n+m) (word x y) (lie u v) := by
  have L := inverse a hn
  have M := inverse b hm
  obtain ⟨q,e,s⟩ := a
  obtain ⟨r,f,t⟩ := b
  have difference : (x:A)*y-(y:A)*x=p.t^(n+m) • (q*r-r*q) := by
    rw [e,f,add_mul,add_mul,one_mul,one_mul,mul_add,mul_one,mul_add,mul_one]
    rw [smul_mul_assoc,mul_smul_comm,smul_smul,smul_mul_assoc,mul_smul_comm,smul_smul,
      pow_add,mul_comm (p.t^m) (p.t^n),smul_sub]
    abel
  refine ⟨(q*r-r*q)*↑x⁻¹*↑y⁻¹,?_,?_⟩
  · rw [← smul_mul_assoc,← smul_mul_assoc,← difference]
    simp only [word,Units.val_mul,sub_mul,mul_assoc,Units.mul_inv,mul_one]
    abel
  simp only [map_mul,map_sub,s,t,L,M,mul_one,lie]

theorem higher (a : lead p n x u) (pos : 0<n)
    (f : A → R) (scale : ∀ (t : R) (x : A), f (t • x)=t*f x) :
    ∃ r : A, f (((x:A)-1)*((x:A)-1)*↑x⁻¹)=p.t^(2*n)*f r ∧ p.at0 r=u*u := by
  have l := inverse a pos
  obtain ⟨v,e,c⟩ := a
  have z : (x:A)-1=p.t^n • v := by rw [e,add_sub_cancel_left]
  refine ⟨v*v*↑x⁻¹,?_,?_⟩
  · rw [z,smul_mul_assoc,mul_smul_comm,smul_smul,smul_mul_assoc,scale,two_mul,pow_add]
  rw [map_mul,map_mul,c,l,mul_one]

end KnotRoundTrip.Next.Jones
