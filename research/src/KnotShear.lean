import VLShear

/-! The real two-wire block in the third slice of the existing tensor.
Tests for the inverse, the braid relation, and the extra condition at
a curl are separate. No ambient isotopy is assumed. -/
namespace KnotRoundTrip.Shear
open VerifierLift VerifierLift.Orbit
open scoped Classical
noncomputable section
variable {I : Type} [Fintype I]

abbrev Wire (I : Type) := I → ℝ
abbrev Triple (I : Type) := Wire I × Wire I × Wire I

def S (R : Sq I) (u v : Wire I) :=
  (u + R.mulVec (u-v), v + R.mulVec (u-v))

def wires (D : Type) (p : Wire I × Wire I) : Port D I → ℝ :=
  Sum.elim (fun _ => 0) (fun t => if t.2 then p.2 t.1 else p.1 t.1)

theorem on_tensor (D : Type) [Fintype D] [DecidableEq D] [DecidableEq I]
    (R : Sq I) (u v : Wire I) :
    (Pencil.encode D R Pencil.c).mulVec (wires D (u,v)) = wires D (S R u v) := by
  change ((1 : Sq (Port D I)) + Pencil.twist D R).mulVec _ = _
  rw [Matrix.add_mulVec,Matrix.one_mulVec]
  funext i
  rcases i with i|⟨i,s⟩
  · simp [Matrix.mulVec,dotProduct,wires,Pencil.twist]
  · cases s <;>
      simp [S,Matrix.mulVec,dotProduct,wires,Pencil.twist,Fintype.sum_sum_type,
        Fintype.sum_prod_type,sub_eq_add_neg,mul_add,Finset.sum_add_distrib,
        add_comm]

theorem compose (R T : Sq I) (u v : Wire I) :
    S T (S R u v).1 (S R u v).2 = S (R+T) u v := by
  simp only [S,add_sub_add_right_eq_sub,Matrix.add_mulVec,add_assoc]

theorem inverse (R : Sq I) (u v : Wire I) :
    S (-R) (S R u v).1 (S R u v).2 = (u,v) := by
  rw [compose,add_neg_cancel]; simp [S]

def s12 (R : Sq I) (t : Triple I) : Triple I :=
  ((S R t.1 t.2.1).1,(S R t.1 t.2.1).2,t.2.2)

def s23 (R : Sq I) (t : Triple I) : Triple I :=
  (t.1,S R t.2.1 t.2.2)

def diff (R : Sq I) (t : Triple I) :=
  s12 R (s23 R (s12 R t)) - s23 R (s12 R (s23 R t))

def YB (R : Sq I) := ∀ t, s12 R (s23 R (s12 R t)) = s23 R (s12 R (s23 R t))

def obstruction (R : Sq I) := R - R*R*R

theorem difference (R : Sq I) (x y z : Wire I) :
    diff R (x,y,z) =
    let u := (obstruction R).mulVec (x-y)
    let v := (obstruction R).mulVec (z-y)
    (u,u+v,v) := by
  simp only [diff,s12,s23,S,obstruction,Prod.mk_sub_mk,Prod.mk.injEq,Matrix.sub_mulVec,
    Matrix.mulVec_add,Matrix.mulVec_sub,Matrix.mulVec_mulVec,Matrix.mul_assoc]
  refine ⟨?_,?_,?_⟩ <;> abel

theorem criterion [DecidableEq I] (R : Sq I) :
    YB R ↔ obstruction R=0 := by
  have zero : YB R ↔ ∀ t, diff R t=0 := by simp only [YB,diff,sub_eq_zero]
  rw [zero]
  constructor
  · intro h
    apply Matrix.ext_of_mulVec_single
    intro j
    have z := h (Pi.single j 1,0,0)
    rw [difference,sub_zero] at z
    rw [Matrix.zero_mulVec]
    exact congrArg Prod.fst z
  · rintro h ⟨x,y,z⟩
    rw [difference,h]
    simp

theorem tripotent [DecidableEq I] (R : Sq I) :
    YB R ↔ R*R*R=R := by rw [criterion,obstruction,sub_eq_zero,eq_comm]

/-- A right curl returning its second output to its second input. -/
theorem loop (R : Sq I) (x y : Wire I) :
    (S R x y).2 = y ↔ R.mulVec (x-y) = 0 := by simp [S]

def UniqueCurl (R : Sq I) := ∀ x : Wire I, ∃! y, (S R x y).2=y

theorem curl_iff (R : Sq I) : UniqueCurl R ↔ Function.Injective R.mulVec := by
  constructor
  · intro h a b eq
    have one : (S R a a).2=a := (loop _ _ _).mpr (by simp)
    have two : (S R a b).2=b := (loop _ _ _).mpr (by rw [Matrix.mulVec_sub,eq,sub_self])
    exact (h a).unique one two
  · intro h x
    refine ⟨x,(loop _ _ _).mpr (by simp),fun y eq => ?_⟩
    have e := (loop _ _ _).mp eq
    rw [Matrix.mulVec_sub,sub_eq_zero] at e
    exact (h e).symm

abbrev Image (R : Sq I) := LinearMap.range (obstruction R).mulVecLin

def expand (R : Sq I) : (Image R × Image R) →ₗ[ℝ] Triple I where
  toFun t := (t.1.val,t.1.val+t.2.val,t.2.val)
  map_add' x y := by simp; abel
  map_smul' a x := by simp [smul_add]

theorem expand_inj (R : Sq I) : Function.Injective (expand R) := by
  intro a b h
  exact Prod.ext (Subtype.ext (congrArg Prod.fst h))
    (Subtype.ext (congrArg (fun t => t.2.2) h))

theorem outputs (R : Sq I) : Set.range (diff R) = (LinearMap.range (expand R) : Set _) := by
  ext t
  constructor
  · rintro ⟨⟨x,y,z⟩,rfl⟩
    rw [difference]
    exact ⟨(⟨_,x-y,rfl⟩,⟨_,z-y,rfl⟩),rfl⟩
  · rintro ⟨⟨⟨u,a,ha⟩,⟨v,b,hb⟩⟩,rfl⟩
    subst u;subst v
    refine ⟨(a,0,b),?_⟩
    rw [difference,sub_zero,sub_zero]
    rfl

def defectRank (R : Sq I) :=
  Module.finrank ℝ (Submodule.span ℝ (Set.range (diff R)))

theorem rank_formula (R : Sq I) : defectRank R = 2*(obstruction R).rank := by
  rw [defectRank,outputs,Submodule.span_eq,LinearMap.finrank_range_of_inj (expand_inj R),
    Module.finrank_prod,two_mul]
  rfl

end
end KnotRoundTrip.Shear
