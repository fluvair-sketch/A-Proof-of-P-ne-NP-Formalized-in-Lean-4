import LActual
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination

/-! On three strands the two consecutive color differences are
updated by right multiplication by the Burau generators at -1.
The alternating sum of the three colors is fixed. -/
namespace KnotRoundTrip.Next.JointLink.Fox
open Matrix
open scoped Classical
noncomputable section
abbrev F := ZMod 3
abbrev Paint := F × F × F
def act (c : F × F) (u : Mat F) : F × F :=
  (c.1*u 0 0+c.2*u 1 0,c.1*u 0 1+c.2*u 1 1)
def diff (v : Paint) := (v.1-v.2.1,v.2.1-v.2.2)
def sum (v : Paint) := v.1-v.2.1+v.2.2
def one (v : Paint) : Paint := (2*v.1-v.2.1,v.1,v.2.2)
def two (v : Paint) : Paint := (v.1,2*v.2.1-v.2.2,v.2.1)
theorem generators (v : Paint) :
    diff (one v)=act (diff v) (a (-1)) ∧
    diff (two v)=act (diff v) (b (-1)) ∧
    sum (one v)=sum v ∧ sum (two v)=sum v := by
  refine ⟨Prod.ext ?_ ?_,Prod.ext ?_ ?_,?_,?_⟩ <;>
    simp [one,two,diff,act,a,b,sum] <;> ring

theorem recover {v w : Paint} (h : diff v=diff w) (s : sum v=sum w) : v=w := by
  obtain ⟨a,b,c⟩ := v;obtain ⟨d,e,f⟩ := w
  simp only [diff,sum,Prod.mk.injEq] at h s ⊢
  obtain ⟨h,l⟩ := h
  refine ⟨?_,?_,?_⟩
  · linear_combination s+l
  · linear_combination s+l-h
  linear_combination s-h

theorem compose (u v : Mat F) (c : F × F) :
    act (act c u) v = act c (u*v) := by
  simp only [act,mul_apply,Fin.sum_univ_two,Prod.mk.injEq]
  constructor <;> ring

def X := first (-1:F) (-1)
def Y := second (-1:F) (-1)
def action (m r : ℕ) := joint X Y m r
theorem detX : det X=1 := (data (show (-1:F)*(-1)=1 by simp)).1
theorem detY : det Y=1 := (data (show (-1:F)*(-1)=1 by simp)).2.1
theorem full_sign :
    X= -(a (-1:F))^2 ∧ Y= -(b (-1:F))^2 := by
  obtain ⟨h,k⟩ := full (show (-1:F)*(-1)=1 by simp)
  exact ⟨h.symm.trans (by simp),k.symm.trans (by simp)⟩

theorem determinant (m r : ℕ) :
    det (1-action m r)= -((m:F)^2) := by
  have q := alex (show (-1:F)*(-1)=1 by simp) m r
  have u := mapped (Int.castRingHom F) (-4) m r
  have w : polynomial (-4:ℤ) m r = (m:ℤ)^2*16^(2^r) := by
    have p := mapped (Polynomial.evalRingHom (R:=ℤ) (-4)) Polynomial.X m r
    rw [Polynomial.coe_evalRingHom,Polynomial.eval_X] at p
    exact p.symm.trans (minus m r)
  rw [w] at u
  have v : (16:F)=1 := by decide
  have e : ((-1:F)+ -1 - 2) = -4 := by ring
  simp only [polynomial,map_mul,map_pow,map_ofNat,map_neg,Int.coe_castRingHom,Int.cast_natCast,
    v,one_pow,mul_one,neg_add_cancel,zero_add] at u
  rw [action,X,Y,q,e,neg_mul,u.symm]

theorem vanish (m r : ℕ) (h : 3∣m) : action m r=1 := by
  obtain ⟨k,rfl⟩ := h
  have triple : X^3= -1 := by
    ext i j;fin_cases i <;> fin_cases j <;> decide +kernel
  let t := motor X Y r
  have comm : X^(3*k)*t=t*X^(3*k) := by
    rw [pow_mul,triple]
    have c : Commute (-(1:Mat F)) t := by rw [Commute,SemiconjBy];simp
    exact c.pow_left k
  have p : det (X^(3*k))=1 := by rw [det_pow,detX,one_pow]
  change X^(3*k)*t*adj (X^(3*k))*adj t=1
  rw [comm,mul_assoc t,(both _ p).1,mul_one,(both _ (safe detX detY _)).1]

def closes (v : Paint) (M : Mat F) := act (diff v) M = diff v
def colors (m r : ℕ) := Finset.univ.filter (fun v : Paint => closes v (action m r))
theorem trivial (M : Mat F) (h : det (1-M)≠0) (v : Paint) :
    closes v M ↔ v.1=v.2.1 ∧ v.2.1=v.2.2 := by
  constructor
  · intro t
    obtain ⟨a,b⟩ := Prod.mk.inj (show
      ((diff v).1*M 0 0+(diff v).2*M 1 0,(diff v).1*M 0 1+(diff v).2*M 1 1) =
        ((diff v).1,(diff v).2) from t)
    have l : (diff v).1*det (1-M)=0 := by
      have e : det (1-M)=(1-M 0 0)*(1-M 1 1)-M 0 1*M 1 0 := by
        simp [det_fin_two]
      rw [e]
      linear_combination (M 1 1-1)*a - M 1 0*b
    have k : (diff v).2*det (1-M)=0 := by
      have e : det (1-M)=(1-M 0 0)*(1-M 1 1)-M 0 1*M 1 0 := by
        simp [det_fin_two]
      rw [e]
      linear_combination (M 0 0-1)*b - M 0 1*a
    exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp l).resolve_right h),
      sub_eq_zero.mp ((mul_eq_zero.mp k).resolve_right h)⟩
  rintro ⟨l,r⟩;simp [closes,act,diff,l,r]

theorem count (m r : ℕ) : (colors m r).card=if 3∣m then 27 else 3 := by
  by_cases h : 3∣m
  · have free (v : Paint) : closes v (action m r) := by simp [closes,act,vanish m r h]
    simp [colors,free,h,Paint,F,ZMod.card]
  have u : det (1-action m r)≠0 := by
    have d : (m:F) ≠0 := mt (ZMod.natCast_eq_zero_iff m 3).mp h
    rw [determinant]
    exact neg_ne_zero.mpr (pow_ne_zero 2 d)
  let f : F → Paint := fun i => (i,i,i)
  have same : colors m r=Finset.univ.image f := by
    ext v
    simp only [colors,Finset.mem_filter,Finset.mem_univ,true_and,trivial _ u,Finset.mem_image]
    constructor
    · rintro ⟨l,k⟩;exact ⟨v.1,Prod.ext rfl (Prod.ext l (l.trans k))⟩
    rintro ⟨i,rfl⟩;exact ⟨rfl,rfl⟩
  have inject : Function.Injective f := fun _ _ eq => (Prod.mk.inj eq).1
  rw [same,Finset.card_image_of_injective _ inject,Finset.card_univ,ite_eq_right h]
  exact ZMod.card _

end
end KnotRoundTrip.Next.JointLink.Fox
