import VLBalanced

/-!
Complete a genuine prefix table without changing its paid row
differences. The inverse takes at most one signed difference per row.
This construction also covers the empty candidate set.
-/
namespace VerifierLift.Orbit
noncomputable section
open scoped Classical
open Equiv
variable {I : Type} [Fintype I] [DecidableEq I]

structure Prefix (I : Type) [Fintype I] [DecidableEq I] where
  live : Finset I
  root : I
  off : root ∉ live
  c : Perm I
  outside : ∀ i, i ∉ live → i≠root → c i=i
  X : Sq I
  row : ∀ i, i ∉ live → ∀ j, X i j=0
  col : ∀ j, j ∉ live → ∀ i, X i j=0
  gap : ∀ i j, X i j-X (c i) j =
    if j ∈ live then (if i=j then 1 else 0)-(if i=root then 1 else 0) else 0

namespace Prefix
variable (b : Prefix I)

def Supports (p : Perm I) := ∀ i, i ∉ b.live → i≠b.root → p i=i

def pin (i : I) := if i ∈ b.live then b.root else i

theorem off_pin (i : I) : b.pin i ∉ b.live := by
  unfold pin
  split
  · exact b.off
  · assumption

theorem fixed_pin {p : Perm I} (hp : b.Supports p) (i : I) :
    b.pin (p i)=b.pin i := by
  by_cases e : p i=i
  · rw [e]
  have h : i ∈ b.live ∨ i=b.root := or_iff_not_imp_left.mpr
    (fun a => Classical.byContradiction fun n => e (hp i a n))
  have k : p i ∈ b.live ∨ p i=b.root := or_iff_not_imp_left.mpr
    (fun a => Classical.byContradiction fun n => e (p.injective (hp (p i) a n)))
  have t (j : I) (on' : j ∈ b.live ∨ j=b.root) : b.pin j=b.root := by
    rcases on' with u|rfl
    · simp [pin,u]
    · simp [pin]
  rw [t _ h,t _ k]

def Q : Sq I := Matrix.of fun i j => if i=b.pin j then 1 else 0
def J : Sq I := b.X + b.Q.transpose

def jump : Sq I := Matrix.of fun i j =>
  if i ∈ b.live then (permM b.c) i j else 0

def K : Sq I := 1-b.jump

theorem col_pin (A : Sq I) (i j : I) : (A*b.Q) i j=A i (b.pin j) := by
  simp [Matrix.mul_apply,Q]

theorem qfixed : b.Q*b.Q=b.Q := by
  ext i j
  rw [col_pin]
  have h : b.pin (b.pin j) = b.pin j := by rw [pin,ite_eq_right (b.off_pin j)]
  simp [Q,h]

theorem qkill : b.X*b.Q=0 := by
  ext i j
  rw [col_pin,b.col _ (b.off_pin j),Matrix.zero_apply]

theorem right {p : Perm I} (hp : b.Supports p) : b.Q * permM p=b.Q := by
  ext i j
  rw [Matrix.mul_apply]
  calc
    _ = ∑ k, (if i=b.pin (p k) then (1:ℝ) else 0) * (if p k=j then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [b.fixed_pin hp]
      rfl
    _ = _ := by
      have h := Equiv.sum_comp p (fun k => (if i=b.pin k then (1:ℝ) else 0) *
        (if k=j then 1 else 0))
      rw [h]
      simp [Q]

theorem jump_apply (A : Sq I) (i j : I) :
    (b.jump*A) i j = if i ∈ b.live then A (b.c i) j else 0 := by
  by_cases h : i ∈ b.live
  · change (b.jump*A) i j = _
    rw [ite_eq_left h,← left b.c A i j]
    simp only [Matrix.mul_apply,jump,Matrix.of_apply,ite_eq_left h]
  · simp [Matrix.mul_apply,jump,h]

theorem close : b.X-permM b.c*b.X=1-b.Q := by
  ext i j
  rw [Matrix.sub_apply,left,b.gap,Matrix.sub_apply,Matrix.one_apply]
  by_cases h : j ∈ b.live <;> simp [Q,pin,h]

theorem addition {p : Perm I} (hp : b.Supports p) :
    permM p*b.J - b.J = permM p*b.X - b.X := by
  ext i j
  rw [Matrix.sub_apply,left,Matrix.sub_apply,left]
  simp only [J,Matrix.add_apply,Matrix.transpose_apply,Q,Matrix.of_apply,b.fixed_pin hp]
  abel

theorem inverse : b.K*b.J=1 := by
  ext i j
  rw [K,Matrix.sub_mul,Matrix.one_mul,Matrix.sub_apply,jump_apply]
  by_cases h : i ∈ b.live
  · rw [ite_eq_left h]
    have m := congrArg (fun M : Sq I => M i j) (b.addition (p:=b.c) b.outside)
    change (permM b.c*b.J-b.J) i j=(permM b.c*b.X-b.X) i j at m
    rw [Matrix.sub_apply,left,Matrix.sub_apply,left] at m
    have g : (1-b.Q) i j = (1 : Sq I) i j := by
      have ne : i≠b.pin j := fun e => b.off_pin j (e ▸ h)
      simp [Q,ne]
    rw [← b.close,Matrix.sub_apply,left] at g
    linarith
  · rw [ite_eq_right h,sub_zero]
    have e : b.pin i=i := by simp [pin,h]
    simp [J,b.row i h,Q,e,Matrix.one_apply,eq_comm]

theorem unitJ : IsUnit b.J.det := by
  have e := congrArg Matrix.det b.inverse
  rw [Matrix.det_mul,Matrix.det_one] at e
  exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul_eq_one e)

def frame : Frame I := ⟨b.X,b.J,b.unitJ,b.c,b.Q,b.close,b.qfixed,b.qkill⟩

theorem allow {p : Perm I} (hp : b.Supports p) : b.frame.Allowed p :=
  ⟨b.addition hp,b.right hp⟩

theorem intended : b.frame.Allowed b.c := b.allow b.outside

end Prefix
end
end VerifierLift.Orbit
