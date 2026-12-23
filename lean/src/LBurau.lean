import LPower

/-! The actual 3-braid reduced Burau matrices of the two generators
and of the two full turns scaled to determinant one. Scalar factors
cancel inside a group commutator. -/
namespace KnotRoundTrip.Next.JointLink
open Matrix
noncomputable section

variable {R : Type} [CommRing R]
def a (q : R) : Mat R := !![-q,1; 0,1]
def b (q : R) : Mat R := !![1,0; q,-q]
def first (q v : R) : Mat R := !![q,v-1; 0,v]
def second (q v : R) : Mat R := !![v,0; 1-q,q]

theorem artin (q : R) : a q*b q*a q=b q*a q*b q := by
  ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [a,b,mul_apply,Fin.sum_univ_two] <;> ring

variable {q v : R}
theorem full (inv : q*v=1) :
    v • (a q)^2=first q v ∧ v • (b q)^2=second q v := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pow_two,a,b,first,second,mul_apply,Fin.sum_univ_two] <;>
    first | linear_combination q*inv | linear_combination -inv |
            linear_combination (1-q)*inv | linear_combination inv

theorem data (inv : q*v=1) :
    det (first q v)=1 ∧ det (second q v)=1 ∧
    trace (first q v)=q+v ∧ trace (second q v)=q+v ∧
    trace (first q v*second q v)=q+v := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;>
    simp [first,second,det_fin_two,trace,Fin.sum_univ_two,mul_apply,inv,mul_comm v q,add_comm v q]
  linear_combination -inv

def value (q v : R) (m r : ℕ) :=
  q+v+trace (joint (first q v) (second q v) m r)

theorem formula (inv : q*v=1) (m r : ℕ) :
    value q v m r=polynomial (q+v-2) m r := by
  obtain ⟨h,k,i,j,l⟩ := data inv
  have e := master h k (j.trans i.symm) (l.trans i.symm) m r
  rw [i] at e
  exact e

theorem alex (inv : q*v=1) (m r : ℕ) :
    det (1-joint (first q v) (second q v) m r)=
      -seq (q+v-2) m^2 * seed (q+v-2) r := by
  obtain ⟨h,k,i,j,l⟩ := data inv
  have e : det (joint (first q v) (second q v) m r)=1 :=
    closed (by rw [det_pow,h,one_pow]) (safe h k r)
  have law (u : Mat R) : det (1-u) = 1-trace u+det u := by
    simp [det_fin_two,trace,Fin.sum_univ_two];ring
  have t := formula inv m r
  rw [value,polynomial] at t
  rw [law,e]
  linear_combination -t

end
end KnotRoundTrip.Next.JointLink
