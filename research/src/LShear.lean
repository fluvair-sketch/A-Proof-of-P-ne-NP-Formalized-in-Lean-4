import LCone
import LPrice

/-! An integral test for *every* connector written with the two
meridians. In particular a zero Y exponent need not mean that the
connector can be removed. The two generators below are the full
turns at q=-1, before scaling each one by -1. -/
namespace KnotRoundTrip.Next.JointLink.Path
open Matrix
noncomputable section

abbrev U := (Mat ℤ)ˣ
def upper (k : ℤ) : Mat ℤ := !![1,2*k;0,1]
def lower (k : ℤ) : Mat ℤ := !![1,0;-2*k,1]
theorem up_det (k : ℤ) : det (upper k)=1 := by simp [upper,det_fin_two]
theorem down_det (k : ℤ) : det (lower k)=1 := by simp [lower,det_fin_two]
def up (k : ℤ) : U := invertible (upper k) (up_det k)
def down (k : ℤ) : U := invertible (lower k) (down_det k)

theorem concrete : upper 1=(a (-1:ℤ))^2 ∧ lower 1=(b (-1:ℤ))^2 := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [upper,lower,a,b,pow_two,mul_apply,Fin.sum_univ_two]

theorem up_add (m n : ℤ) : up (m+n)=up m*up n := by
  apply Units.ext
  change upper (m+n)=upper m*upper n
  ext i j
  fin_cases i <;> fin_cases j <;> simp [upper,mul_apply,Fin.sum_univ_two]
  ring
theorem down_add (m n : ℤ) : down (m+n)=down m*down n := by
  apply Units.ext
  change lower (m+n)=lower m*lower n
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lower,mul_apply,Fin.sum_univ_two]
  ring

theorem scaled {G : Type} [Group G] (f : ℤ → G) (e : ∀ m n, f (m+n)=f m*f n)
    (m : ℤ) : f 1^m=f m := by
  have zero : f 0=1 := mul_left_cancel (a:=f 0)
    (by rw [← e,add_zero,mul_one])
  have h (n : ℕ) : f 1^(n:ℤ)=f n := by
    induction n with
    | zero => simp [zero]
    | succ n ih => rw [Nat.cast_succ,zpow_add,zpow_one,ih,e]
  cases m with
  | ofNat n => exact h n
  | negSucc n =>
    change f 1^(-((n+1:ℕ):ℤ))=f (-((n+1:ℕ):ℤ))
    rw [zpow_neg,h]
    exact mul_left_cancel (a:=f ((n+1:ℕ):ℤ)) (by rw [mul_inv_cancel,←e,add_neg_cancel,zero])

def matrix (w : Word) : Mat ℤ := ↑(paint (up 1) (down 1) w : U)

theorem upper_step (k : ℤ) (w : Word) :
    matrix ((true,k)::w)=upper k*matrix w := by
  rw [matrix,paint,scaled up up_add];rfl
theorem lower_step (k : ℤ) (w : Word) :
    matrix ((false,k)::w)=lower k*matrix w := by
  rw [matrix,paint,scaled down down_add];rfl

theorem action (w : Word) :
    det (matrix w)=1 ∧ matrix w 0 0=(walk w).1 ∧ matrix w 1 0=(walk w).2 := by
  induction w with
  | nil => simp [matrix,paint,walk]
  | cons e w ih =>
    obtain ⟨p,r,s⟩ := ih
    obtain ⟨_|_,k⟩ := e
    · rw [lower_step,det_mul,down_det,p]
      simp [walk,lower,mul_apply,Fin.sum_univ_two,r,s];ring
    rw [upper_step,det_mul,up_det,p]
    simp [walk,upper,mul_apply,Fin.sum_univ_two,r,s]

def reading (m : ℕ) (w : Word) :=
  trace (↑(Artin.tie ((up 1)^m) (paint (up 1) (down 1) w)) : Mat ℤ)-2

theorem square (m : ℕ) (w : Word) : reading m w=(2*(m:ℤ)*(walk w).2)^2 := by
  have e : (up 1)^m=up (m:ℤ) := by rw [← zpow_natCast,scaled up up_add]
  have h : det (↑((up 1)^m) : Mat ℤ)=1 := by rw [e];exact up_det _
  have l : det (↑(paint (up 1) (down 1) w) : Mat ℤ)=1 := (action w).1
  rw [reading,expand h l,e]
  change deficit (upper (m:ℤ)) (matrix w)=_
  rw [determinant _ _ (up_det _) (action w).1,← (action w).2.2]
  simp only [lie,det_fin_two,Matrix.sub_apply,Matrix.mul_apply,Fin.sum_univ_two]
  simp [upper]
  ring

theorem complete (m : ℕ) (w : Word) :
    (reading m w=0 ↔ m=0 ∨ (walk w).2=0) ∧
    (reading m w=0 ↔ ∀ (G : Type) [Group G] (X Y : G),
      Artin.tie (X^m) (paint X Y w)=1) := by
  have p : reading m w=0 ↔ m=0 ∨ (walk w).2=0 := by rw [square];simp
  refine ⟨p,⟨fun z G _ X Y => ?_,fun h => ?_⟩⟩
  · rcases p.mp z with rfl|e
    · simp [Artin.tie]
    obtain ⟨k,t⟩ := flat X Y w e
    rw [t,Artin.tie];group
  rw [reading,h U (up 1) (down 1),Units.val_one];simp [trace]

end
end KnotRoundTrip.Next.JointLink.Path
