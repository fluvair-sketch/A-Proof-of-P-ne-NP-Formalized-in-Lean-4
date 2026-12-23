import LRange
import LTime

/-! The actual Laurent coefficients of the Burau trace of the selected
three-braid. Both extremal coefficients are nonzero. The price reads
straight off the support of this word without a marked axis. -/
namespace KnotRoundTrip.Next.JointLink.Laurent
open Complexity BarrierRoundTrip
open Stars (W)
open Plain (price sound discarded)
open Thread (Built)
open Polynomial
noncomputable section

def current (m r : ℕ) := value (letter 1) (letter (-1)) m r

theorem identified (m r : ℕ) : current m r=apply (chart m r) := by
  have p := mapped apply X m r
  have e : apply X=z := eval₂_X _ _
  rw [e] at p
  exact (formula inv m r).trans p.symm

theorem nonzero (m r : ℕ) : chart m r≠0 := by
  apply nz
  cases m with
  | zero =>
    have d : natDegree ((X : Z)+4)=1 := by simpa using (linear 4)
    simp [chart,polynomial,seq,d]
  | succ m => rw [degree];have := Nat.two_pow_pos r;omega

theorem endpoints (m r : ℕ) : Covers (current m r) (chart m r).natDegree := by
  rw [identified]
  exact actual (nonzero m r)

theorem cost {x y : W} {d : W → Bool} (h : Built x y) :
    Covers (current (discarded x y d).card 0) (price x y d) := by
  have e := hinge (discarded x y d).card
  rw [breadth] at e
  rw [Plain.amount h]
  have m : (chart (discarded x y d).card 0).natDegree=1+2*(discarded x y d).card :=
    Nat.eq_of_mul_eq_mul_left (by decide : 0<2) e
  rw [←m]
  exact endpoints _ _

theorem printed {x y : W} {d : W → Bool} (h : Built x y) (s : sound x y d)
    (many : 3≤price x y d) (r : ℕ) :
    ∃ (k n : ℕ), (discarded x y d).card=k+1 ∧
    Covers (current (discarded x y d).card r) n ∧
    (Artin.picture (2*k+1) r).length=2*n ∧
    (∀ (G : Type) [Group G] (a b : G), Artin.relation a b →
      travel (a^2) (b^2) r x y d=(a^2)^r*Artin.run a b (Artin.picture (2*k+1) r)*((a^2)^r)⁻¹) := by
  have a := Plain.amount h d
  obtain ⟨k,t⟩ : ∃ k, (discarded x y d).card=k+1 := ⟨(discarded x y d).card-1,by omega⟩
  refine ⟨k,_,t,endpoints _ _,?_,?_⟩
  · rw [t,Artin.crossing,degree];ring
  intro G _ u v rel
  obtain ⟨j,l,w,_,_⟩ := JointLink.length h s u v rel r many
  have eq : j=k := by omega
  rwa [eq] at w

end
end KnotRoundTrip.Next.JointLink.Laurent
