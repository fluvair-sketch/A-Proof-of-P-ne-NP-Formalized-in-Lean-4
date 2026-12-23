import JTunnel
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors

/-! An actual Laurent-polynomial family. No existence hypothesis on
a trace model. U=A². The integer C in Coefficient satisfies
  2 * raw difference = (U−1)^8 Q,     Q(1)=−1024 C.
The standard normalized substitution U=exp(−h/2) has C as its
coefficient of h^8. -/
namespace KnotRoundTrip.Next.Jones.Laurent
open Five Brunnian
noncomputable section
abbrev L := AddMonoidAlgebra ℤ ℤ
def monomial (i : ℤ) : L := AddMonoidAlgebra.single i 1
def eval : L →+* ℤ :=
  (AddMonoidAlgebra.lift ℤ ℤ ℤ (1 : Multiplicative ℤ →* ℤ)).toRingHom
theorem at_one (i : ℤ) : eval (monomial i)=1 := by
  change AddMonoidAlgebra.lift ℤ ℤ ℤ (1 : Multiplicative ℤ →* ℤ)
    (AddMonoidAlgebra.single i 1)=_
  rw [AddMonoidAlgebra.lift_single];simp

def ground : Ground L where
  u := monomial 1
  v := monomial (-1)
  uv := by simp [monomial,AddMonoidAlgebra.single_mul_single,AddMonoidAlgebra.one_def]
  ε := eval
  eu := at_one _
  ev := at_one _

def t := monomial 1-1
theorem regular : t≠0 := by
  apply sub_ne_zero.mpr
  intro h
  have e := congrArg (fun a : L => a.coeff 0) h
  simp [monomial] at e

def difference (q : Flags) := ground.model.gain q
def Coefficient (z : L) (c : ℤ) :=
  ∃ a : L, 2*z=t^8*a ∧ eval a= -1024*c

theorem unique {z : L} {a b : ℤ} (l : Coefficient z a) (r : Coefficient z b) : a=b := by
  obtain ⟨u,h,x⟩ := l
  obtain ⟨v,k,y⟩ := r
  have e : u=v := mul_left_cancel₀ (pow_ne_zero 8 regular) (h.symm.trans k)
  rw [e] at x
  omega

theorem zero : Coefficient 0 0 :=
  ⟨0,by rw [mul_zero,mul_zero],by rw [map_zero,mul_zero]⟩

theorem measured (q : Flags) :
    Coefficient (difference q) (unit8*magnus 4 (emit q four 0)) := by
  obtain ⟨a,h,e⟩ := ground.model.coefficient q
  refine ⟨a,h,?_⟩
  change eval a=magnus 4 (emit q four 0)*unit8*(2*(-2)*2^8) at e
  rw [e];ring

theorem on (q : Flags) (v : lit q four 0) : Coefficient (difference q) (-48) := by
  have a := measured q
  have e : magnus 4 (emit q four 0)=1 := (Brunnian.exact q four).1.mp v
  rwa [e,mul_one,calibrated] at a

theorem exact (q : Flags) :
    (difference q=0 ↔ groupWord (emit q four 0)=1) ∧
    (Coefficient (difference q) (-48) ↔ lit q four 0) ∧
    (Coefficient (difference q) 0 ↔ ¬lit q four 0) := by
  have e := (Brunnian.exact q four).2.1
  by_cases h : lit q four 0
  · have a := on q h
    have z : ¬Coefficient (difference q) 0 := fun b => (by decide : (-48:ℤ)≠0) (unique a b)
    have ne : difference q≠0 := fun p => z (p.symm ▸ zero)
    exact ⟨iff_of_false ne (mt e.mpr (not_not.mpr h)),iff_of_true a h,
      iff_of_false z (not_not.mpr h)⟩
  have v : difference q=0 := (ground.model.zero q h).2
  have blank : Coefficient (difference q) 0 := by rw [v];exact zero
  exact ⟨iff_of_true v (e.mp h),
    iff_of_false (fun a => (by decide : (-48:ℤ)≠0) (unique a blank)) h,iff_of_true blank h⟩

end
end KnotRoundTrip.Next.Jones.Laurent
