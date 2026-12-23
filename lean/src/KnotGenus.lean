import KnotShear
import VLArithmeticGap

/-!
A cubic test for an actual permutation rewire.
Both X-PₚX and PₚX-P𝑐X have the same Yang--Baxter defect rank.
The argument uses real sums of squares. It does not reduce modulo three.
-/
namespace KnotRoundTrip.Surface
open VerifierLift VerifierLift.Orbit
open KnotRoundTrip.Shear
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]
open scoped Classical

def energy (v : Wire I) := ∑ i, (v i)^2

omit [DecidableEq I] in
theorem rigid (y v : Wire I) (r : energy (y+v)=energy y) (s : energy (y-v)=energy y) :
    v=0 := by
  have parallelogram :
      energy (y+v) + energy (y-v) = 2*energy y + 2*energy v := by
    unfold energy
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Pi.add_apply,Pi.sub_apply]
    ring
  have z : energy v=0 := by linarith
  funext i
  have e : (v i)^2=0 := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => sq_nonneg (v j))).mp z i (Finset.mem_univ _)
  exact sq_eq_zero_iff.mp e

theorem no_negative (X A C : Sq I) (fixed : C*A=A)
    (left : ∀ v, energy ((X-A).mulVec v)=energy (X.mulVec v))
    (right : ∀ v, energy ((X-C).mulVec v)=energy (X.mulVec v)) :
    IsUnit (1+A).det := by
  have ker (v : Wire I) (z : ((1 : Sq I)+A).mulVec v=0) : v=0 := by
    rw [Matrix.add_mulVec,Matrix.one_mulVec,add_comm,add_eq_zero_iff_eq_neg] at z
    have t : C.mulVec v=v := by
      have e := congrArg (fun M : Sq I => M.mulVec v) fixed
      change (C*A).mulVec v=A.mulVec v at e
      rw [← Matrix.mulVec_mulVec,z,Matrix.mulVec_neg,neg_inj] at e
      exact e
    have h := left v
    have k := right v
    rw [Matrix.sub_mulVec,z,sub_neg_eq_add] at h
    rw [Matrix.sub_mulVec,t] at k
    exact rigid _ _ h k
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro x y eq
  exact sub_eq_zero.mp (ker (x-y) (by rw [Matrix.mulVec_sub,eq,sub_self]))

theorem isometry (p : Equiv.Perm I) (X : Sq I) (v : Wire I) :
    energy ((permM p * X).mulVec v) = energy (X.mulVec v) := by
  rw [← Matrix.mulVec_mulVec]
  simp only [energy,act]
  exact Equiv.sum_comp p (fun j => (X.mulVec v j)^2)

omit [DecidableEq I] in
theorem reflect (X : Sq I) (v : Wire I) : energy ((-X).mulVec v)=energy (X.mulVec v) := by
  simp [energy,Matrix.neg_mulVec]

theorem ranks (A : Sq I) (hu : IsUnit (1+A).det) :
    (obstruction A).rank = (A*(1-A)).rank := by
  have f : obstruction A=A*(1-A)*(1+A) := by
    rw [obstruction,Matrix.mul_add,Matrix.mul_one,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul]
    abel
  rw [f,Matrix.rank_mul_eq_left_of_isUnit_det _ _ hu]

variable (b : Frame I) {p : Equiv.Perm I}

def residual (b : Frame I) (p : Equiv.Perm I) := permM p*b.X-permM b.c*b.X

theorem paired (hc : b.Allowed b.c) (hp : b.Allowed p) :
    (obstruction (b.D p)).rank=b.extra p ∧
    (obstruction (residual b p)).rank=b.extra p := by
  let A := b.D p
  let B := residual b p
  let C := (1 : Sq I)-b.Q
  have pair : A+B=C := by
    unfold A B C Frame.D residual
    rw [sub_add_sub_cancel,b.close]
  have qa : b.Q*A=0 := by
    unfold A Frame.D
    rw [Matrix.mul_sub,← Matrix.mul_assoc,hp.2,sub_self]
  have aq : A*b.Q=0 := by
    unfold A Frame.D
    rw [Matrix.sub_mul,Matrix.mul_assoc,b.kill,Matrix.mul_zero,sub_self]
  have qb : b.Q*B=0 := by
    unfold B residual
    rw [Matrix.mul_sub,← Matrix.mul_assoc,← Matrix.mul_assoc,hp.2,hc.2,sub_self]
  have ca : C*A=A := by rw [show C=1-b.Q from rfl,Matrix.sub_mul,Matrix.one_mul,qa,sub_zero]
  have cb : C*B=B := by rw [show C=1-b.Q from rfl,Matrix.sub_mul,Matrix.one_mul,qb,sub_zero]
  have e : C=b.X-permM b.c*b.X := b.close.symm
  have ua : IsUnit (1+A).det := by
    apply no_negative b.X A C ca
    · intro v;rw [show b.X-A=permM p*b.X from sub_sub_cancel _ _,isometry]
    · intro v;rw [e,sub_sub_cancel,isometry]
  have ub : IsUnit (1+B).det := by
    apply no_negative (-(permM b.c*b.X)) B C cb
    · intro v
      have t : -(permM b.c*b.X)-B= -(permM p*b.X) := by unfold B residual;abel
      rw [t,reflect,reflect,isometry,isometry]
    · intro v
      have t : -(permM b.c*b.X)-C= -b.X := by rw [e];abel
      rw [t,reflect,reflect,isometry]
  have overlap : B*(1-B)=A*(1-A) := by
    have k : 1-A=b.Q+B := by rw [show B=C-A from by rw [← pair];abel];unfold C;abel
    have l : 1-B=A+b.Q := by rw [show B=C-A from by rw [← pair];abel];unfold C;abel
    rw [show B*(1-B)=(1-B)*B from by
      rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,Matrix.one_mul],
      l,k,Matrix.add_mul,Matrix.mul_add,aq,qb,add_zero,zero_add]
  exact ⟨ranks A ua,(ranks B ub).trans (congrArg Matrix.rank overlap)⟩

open VerifierLift.Loop
open BarrierRoundTrip Complexity
open VerifierLift.Source (Word)
variable {x : Word} {p' : Equiv.Perm (SlotX x)}

theorem measures (hp : supported x p') :
    (obstruction ((profile x).frame.D p')).rank = 2*genus x p' ∧
    (obstruction (residual (profile x).frame p')).rank = 2*genus x p' := by
  have h := paired (profile x).frame (profile x).intended ((profile x).allow hp)
  have e : (profile x).frame.extra p' = load x p' := by
    rw [load,DefectBill.excess,pay_matrix]; rfl
  rw [e,(geometry hp).2.1] at h
  exact h

theorem failure_rank (hp : supported x p') :
    defectRank ((profile x).frame.D p')=4*genus x p' ∧
    defectRank (residual (profile x).frame p')=4*genus x p' := by
  rw [rank_formula,rank_formula,(measures hp).1,(measures hp).2]
  omega

theorem flat (hp : supported x p') :
    (YB ((profile x).frame.D p') ↔ genus x p'=0) ∧
    (YB (residual (profile x).frame p') ↔ genus x p'=0) := by
  rw [criterion,criterion,← DefectBill.zero_rank,← DefectBill.zero_rank,
    (measures hp).1,(measures hp).2]
  omega

theorem program {f : Word → Word} (hp : supported x p')
    (ok : square x (fun a => Prow x (f (pair x a))) = permM p'*X x) :
    defectRank (errors f x) = 4*genus x p' ∧
    (YB (errors f x) ↔ genus x p'=0) ∧
    (Orbit.length p'=count x → (YB (errors f x) ↔ p'=clock x)) := by
  have e : errors f x=residual (profile x).frame p' := by
    rw [errors,ok,← moved_X];rfl
  rw [e]
  refine ⟨(failure_rank hp).2,(flat hp).2,fun full => ?_⟩
  rw [(flat hp).2,← (full_cycle hp full).2.1,(geometry hp).2.1]
  omega

end
end KnotRoundTrip.Surface
