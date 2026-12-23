import JAnswer
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Data.Fintype.BigOperators

/-! Realize the weighted trace and the specialization on actual
32-by-32 matrices. Work in the centralizer of K to get cyclicity. -/
namespace KnotRoundTrip.Next.Jones.Five
open Matrix
noncomputable section

abbrev M (R : Type) := Matrix Basis Basis R
def evaluate : M ℤ →+* Op where
  toFun X := { toFun := fun v => X *ᵥ v
               map_zero' := mulVec_zero _
               map_add' := mulVec_add _ }
  map_one' := by
    apply AddMonoidHom.ext
    intro v
    change (1:M ℤ) *ᵥ v=v
    exact one_mulVec v
  map_zero' := by
    apply AddMonoidHom.ext
    intro v
    change (0:M ℤ) *ᵥ v=0
    exact zero_mulVec v
  map_add' X Y := by
    apply AddMonoidHom.ext
    intro v
    exact add_mulVec X Y v
  map_mul' X Y := by
    apply AddMonoidHom.ext
    intro v
    exact (mulVec_mulVec v X Y).symm

theorem diag (T : M ℤ) (i : Basis) : diagonal (evaluate T) i=T i i := by
  change (T *ᵥ (fun j => if j=i then (1:ℤ) else 0)) i=_
  simp [mulVec,dotProduct]

theorem correct_trace (T : M ℤ) : tr (evaluate T)=T.trace := by
  simp only [tr,both,diag,Matrix.trace,Matrix.diag_apply,Fintype.sum_prod_type,
    Fintype.sum_bool]
  abel

structure Ground (R : Type) [CommRing R] where
  u : R
  v : R
  uv : u*v=1
  ε : R →+* ℤ
  eu : ε u=1
  ev : ε v=1

namespace Ground
variable {R : Type} [CommRing R] (s : Ground R)

def entry (b : Bool) := if b then -s.v else -s.u
def weight (i : Basis) :=
  s.entry i.1 * s.entry i.2.1 * s.entry i.2.2.1 * s.entry i.2.2.2.1 * s.entry i.2.2.2.2
def K : M R := Matrix.diagonal s.weight
def space := Subalgebra.centralizer R ({s.K} : Set (M R))
abbrev A := ↥s.space

theorem commutes (a : s.A) : s.K*a.val=a.val*s.K :=
  a.property _ rfl

def close : Trace R s.A where
  f a := Matrix.trace (s.K*a.val)
  add := by intro a b;change (s.K*(a.val+b.val)).trace=_;rw [mul_add,Matrix.trace_add]
  sub := by intro a b;change (s.K*(a.val-b.val)).trace=_;rw [mul_sub,Matrix.trace_sub]
  scale := by
    intro t a
    change Matrix.trace (s.K*(t • a.val))=_
    rw [mul_smul_comm,trace_smul];rfl
  rotate := by
    intro a b
    change Matrix.trace (s.K*(a.val*b.val))=Matrix.trace (s.K*(b.val*a.val))
    rw [←mul_assoc,trace_mul_cycle,←s.commutes b,mul_assoc]

def specialize : s.A →+* Op :=
  evaluate.comp (s.ε.mapMatrix.comp s.space.val.toRingHom)

def point : Point R s.A Op where
  t := s.u-1
  at0 := s.specialize
  drop := by
    intro a
    have h : s.ε.mapMatrix ((s.u-1) • a.val)=0 := by
      ext i j
      change s.ε (((s.u-1) • a.val) i j)=0
      rw [Matrix.smul_apply,smul_eq_mul,map_mul,map_sub,map_one,s.eu,sub_self,zero_mul]
    change evaluate (s.ε.mapMatrix ((s.u-1) • a.val))=0
    rw [h,map_zero]

theorem factor (i : Basis) : s.ε (s.weight i)= -1 := by
  have q (b : Bool) : s.ε (s.entry b)= -1 := by
    cases b <;> simp [entry,s.eu,s.ev]
  simp [weight,q]

theorem compatibility (a : s.A) : s.ε (s.close.f a)= -tr (s.point.at0 a) := by
  change s.ε (Matrix.trace (s.K*a.val))= -tr (evaluate (s.ε.mapMatrix a.val))
  rw [correct_trace]
  simp only [Matrix.trace,Matrix.diag_apply,map_sum,K,Matrix.diagonal_mul,map_mul,
    factor,neg_one_mul,Finset.sum_neg_distrib]
  rfl

end Ground
end
end KnotRoundTrip.Next.Jones.Five
