import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-! Two by two identities for the reduced Burau calculation. Everything
here works over any commutative ring. A determinant-one condition is
always explicit, including for the matrices used as inverses. -/
namespace KnotRoundTrip.Next.JointLink
open Matrix
noncomputable section
abbrev Mat (R : Type) := Matrix (Fin 2) (Fin 2) R
variable {R : Type} [CommRing R]

def adj (x : Mat R) : Mat R := !![x 1 1,-x 0 1; -x 1 0,x 0 0]
def bracket (x y : Mat R) : Mat R := x*y*adj x*adj y
def deficit (x y : Mat R) := trace (bracket x y)-2
def lie (x y : Mat R) := x*y-y*x

theorem both (x : Mat R) (h : det x=1) : x*adj x=1 ∧ adj x*x=1 := by
  rw [det_fin_two] at h
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [adj,mul_apply,Fin.sum_univ_two] <;> first | linear_combination h | ring

theorem unit_det (x : Mat R) (h : det x=1) : det (adj x)=1 := by
  rw [det_fin_two] at h
  simp [det_fin_two,adj]
  linear_combination h

def invertible (x : Mat R) (h : det x=1) : (Mat R)ˣ :=
  ⟨x,adj x,(both _ h).1,(both _ h).2⟩

theorem closed {x y : Mat R} (h : det x=1) (k : det y=1) : det (bracket x y)=1 := by
  rw [bracket,det_mul,det_mul,det_mul,h,k,unit_det x h,unit_det y k]
  simp

theorem cayley (x : Mat R) (h : det x=1) : x*x=trace x • x-1 := by
  rw [det_fin_two] at h
  ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [trace,mul_apply,Fin.sum_univ_two] <;> first | linear_combination -h | ring

theorem determinant (x y : Mat R) (h : det x=1) (k : det y=1) :
    deficit x y = -det (lie x y) := by
  have raw : trace (bracket x y) + det (lie x y) = 2*det x*det y := by
    simp only [bracket,lie,trace,diag_apply,Fin.sum_univ_two,det_fin_two,Matrix.sub_apply,mul_apply,adj]
    simp
    ring
  rw [h,k] at raw
  unfold deficit
  linear_combination raw

theorem fricke (x y : Mat R) (h : det x=1) (k : det y=1) :
    deficit x y=(trace x)^2+(trace y)^2+(trace (x*y))^2-
        trace x*trace y*trace (x*y)-4 := by
  have raw : -det (lie x y)=(trace x)^2*det y+(trace y)^2*det x+(trace (x*y))^2-
      trace x*trace y*trace (x*y)-4*det x*det y := by
    simp only [lie,trace,diag_apply,Fin.sum_univ_two,det_fin_two,Matrix.sub_apply,mul_apply]
    ring
  rw [determinant x y h k,raw,h,k];ring

theorem cyclic (x y : Mat R) (h : det x=1) (k : det y=1) :
    trace (x*bracket x y)=trace x*trace (bracket x y)-trace x := by
  have t : trace (y*adj x*adj y) = trace x := by
    rw [trace_mul_comm,← mul_assoc, (both y k).2,one_mul]
    simp [trace,adj,Fin.sum_univ_two,add_comm]
  rw [bracket,← mul_assoc,← mul_assoc,← mul_assoc,cayley x h]
  simp only [sub_mul,smul_mul_assoc,one_mul,trace_sub,trace_smul,t,smul_eq_mul]

theorem recur (x y : Mat R) (h : det x=1) (k : det y=1) :
    deficit x (bracket x y)=deficit x y*(deficit x y-((trace x)^2-4)) := by
  rw [fricke x _ h (closed h k),cyclic x y h k]
  unfold deficit;ring

end
end KnotRoundTrip.Next.JointLink
