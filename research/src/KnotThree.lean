import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Ring

/-! Testing the same cubic equation over the three colours.
The two hypotheses on prefix differences are stated explicitly.
In the ordered m-label model Jv at i is the sum of v[0..i].
The completion column drops out when differencing along p. -/
namespace KnotRoundTrip.Three
open scoped Classical
noncomputable section
abbrev K := ZMod 3
abbrev V (I : Type) := I → K
variable {I : Type} [Fintype I]

def edge (p : Equiv.Perm I) (x : V I) : V I := fun i => x i-x (p i)
def full (p : Equiv.Perm I) := ∀ x : V I, edge p x=0 → ∀ i j, x i=x j
def norm2 (v : V I) := ∑ i, (v i)^2
def cubic (A : V I →ₗ[K] V I) := ∀ v, A (A (A v))=A v

theorem balanced (p : Equiv.Perm I) (x : V I) : ∑ i, edge p x i=0 := by
  unfold edge
  rw [Finset.sum_sub_distrib,Equiv.sum_comp p x,sub_self]

theorem norm_eq (p : Equiv.Perm I) (x : V I) : norm2 (x ∘ p)=norm2 x :=
  Equiv.sum_comp p (fun i => (x i)^2)

theorem zero_norm (p c : Equiv.Perm I) (v y : V I)
    (go : edge p y= -v) (back : edge c y=v) : norm2 v=0 := by
  have e : y+v=y ∘ p := by
    funext i
    have h : y i-y (p i) = -(v i) := congrFun go i
    change y i + v i = y (p i)
    calc
      y i + v i = y i - (y i-y (p i)) := by rw [h,sub_neg_eq_add]
      _ = _ := sub_sub_cancel _ _
  have d : y-v=y ∘ c := by
    funext i
    have h : y i-y (c i)=v i := congrFun back i
    change y i - v i = y (c i)
    rw [← h,sub_sub_cancel]
  have par : norm2 (y+v) + norm2 (y-v) = 2*norm2 y+2*norm2 v := by
    unfold norm2
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Pi.add_apply,Pi.sub_apply]
    ring
  rw [e,d,norm_eq,norm_eq,← two_mul,eq_comm,add_eq_left] at par
  exact (by decide : ∀ z : K, 2*z=0 → z=0) _ par

def atPoint (a : I) : V I := fun i => if i=a then 1 else 0

theorem two_units {a b : I} (ne : a ≠ b) :
    norm2 (atPoint a-atPoint b) ≠ 0 := by
  have eq (i : I) :
      ((atPoint a-atPoint b) i)^2 = (if i=a then (1:K) else 0) + (if i=b then 1 else 0) := by
    by_cases h : i=a
    · subst i;simp [atPoint,ne]
    · by_cases k : i=b <;> simp [atPoint,h,k,Ne.symm ne]
  rw [norm2]
  simp only [eq,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  decide

/-- With a single cycle on p the mod-3 braid test loses no *zero*
information. No preservation of the numerical rank is asserted. -/
theorem full_test (p c : Equiv.Perm I) (A : V I →ₗ[K] V I)
    (cycle : full p)
    (integrate : ∀ v : V I, (∑ i, v i)=0 → ∃ y, edge c y=v)
    (prefixLaw : ∀ y, A (edge c y)=edge p y)
    (yb : cubic A) : p=c := by
  have kernel (v : V I) (sum : ∑ i, v i=0) (z : A v=0) : v=0 := by
    obtain ⟨w,eq⟩ := integrate v sum
    have k : edge p w=0 := by rw [← prefixLaw,eq,z]
    rw [← eq]
    funext i
    exact sub_eq_zero.mpr (cycle w k i (c i))
  have all (x : V I) : norm2 (edge c x - edge p x)=0 := by
    let v := edge c x - edge p x
    have sum : ∑ i, v i=0 := by simp only [v,Pi.sub_apply,Finset.sum_sub_distrib,
      balanced,sub_self]
    obtain ⟨y,r⟩ := integrate v sum
    have k : A (v+A v)=0 := by
      change A ((edge c x-edge p x)+A (edge c x-edge p x))=0
      rw [← prefixLaw x,map_add,map_sub,map_sub,yb]
      abel
    have zer : ∑ i, (v+A v) i = 0 := by
      have d : A v = edge p y := by rw [← prefixLaw,r]
      simp only [Pi.add_apply,Finset.sum_add_distrib,sum,d,balanced,add_zero]
    have inv : edge p y= -v := by
      rw [← prefixLaw,r]
      exact eq_neg_of_add_eq_zero_left (by rw [add_comm];exact kernel _ zer k)
    exact zero_norm p c v y inv r
  apply Equiv.ext
  intro i
  by_contra bad
  let j := c.symm (p i)
  have ne : i≠j := fun e => bad (by rw [show c i=c j from congrArg c e];simp [j])
  have n := all (atPoint (p i))
  have e : edge c (atPoint (p i)) - edge p (atPoint (p i))=atPoint i-atPoint j := by
    funext a
    have iff' : c a=p i ↔ a=j := by rw [show j=c.symm (p i) from rfl,Equiv.eq_symm_apply]
    simp only [Pi.sub_apply,edge,atPoint,p.injective.eq_iff,iff']
    abel
  exact two_units ne (e ▸ n)

end
end KnotRoundTrip.Three
