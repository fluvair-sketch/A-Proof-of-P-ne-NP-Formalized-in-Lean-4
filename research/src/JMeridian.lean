import JFive
import Mathlib.Tactic.LinearCombination

/-! Algebraic verification of the hypotheses of the leading term
formula for the Temperley--Lieb meridian. u=A², v=A⁻², t=u−1.
E may already be transported to the reader via a braid conjugation. -/
namespace KnotRoundTrip.Next.Jones
variable {R A B : Type} [CommRing R] [Ring A] [Algebra R A] [Ring B]

def turn (u v : R) (e : A) : A := u • (1:A)+(1-v^2) • e

theorem two_turns (u v : R) (uv : u*v=1) (e : A) (tl : e*e=(-(u+v)) • e) :
    turn u v e * turn v u e=1 := by
  have h : u*(1-u^2)+((1-v^2)*v+(1-v^2)*(1-u^2)*(-(u+v)))=0 := by
    calc
      _ = u*v*(u+v)*(1-u*v) := by ring
      _ = _ := by rw [uv,sub_self,mul_zero]
  unfold turn
  rw [add_mul,mul_add,mul_add,smul_mul_assoc,mul_smul_comm,smul_smul,one_mul,
    smul_mul_assoc,mul_smul_comm,smul_smul,one_mul,smul_mul_assoc,mul_smul_comm,smul_smul,
    mul_one,smul_mul_assoc,mul_smul_comm,smul_smul,tl,smul_smul,uv,one_smul]
  rw [add_assoc,←add_smul,←add_smul,h,zero_smul,add_zero]

def meridian (u v : R) (uv : u*v=1) (e : A) (tl : e*e=(-(u+v)) • e) : Aˣ where
  val := turn u v e
  inv := turn v u e
  val_inv := two_turns u v uv e tl
  inv_val := two_turns v u ((mul_comm v u).trans uv) e (by rwa [add_comm])

variable {u v : R} (uv : u*v=1) (e : A) (tl : e*e=(-(u+v)) • e)

theorem polynomial : quadratic R (meridian u v uv e tl) := by
  refine ⟨v+u^3,-u^2,?_⟩
  change turn v u e=(v+u^3) • (1:A)+(-u^2) • turn u v e
  have a : v+u^3+ -u^2*u=v := by ring
  have b : -u^2*(1-v^2)=1-u^2 := by
    calc
      _ = (u*v)^2-u^2 := by ring
      _ = _ := by rw [uv,one_pow]
  unfold turn
  rw [smul_add,smul_smul,smul_smul,←add_assoc,←add_smul,a,b]

theorem tangent (p : Point R A B) (t : p.t=u-1) :
    lead p 1 (meridian u v uv e tl) (1+2*p.at0 e) := by
  have l (a : A) : p.at0 (u • a)=p.at0 a := by
    have h := p.drop a
    rw [t,sub_smul,one_smul,map_sub] at h
    exact sub_eq_zero.mp h
  have r (a : A) : p.at0 (v • a)=p.at0 a := by
    rw [← l (v • a),smul_smul,uv,one_smul]
  have a : (u-1)*(v+v^2)=1-v^2 := by
    calc
      _ = u*v*(1+v)-v-v^2 := by ring
      _ = _ := by rw [uv];ring
  refine ⟨1+(v+v^2) • e,?_,?_⟩
  · change turn u v e=_
    rw [turn,t,pow_one,smul_add,smul_smul,a,sub_smul u 1 (1:A),one_smul]
    abel
  rw [map_add,map_one,add_smul,map_add,r,pow_two,mul_smul,r,r,two_mul]
end KnotRoundTrip.Next.Jones
