import VLOrbit

/-!
The price of a proposed permutation is the sum of two permutation
distances plus the unchanged coordinates. The proof works on the original
matrix size; it does not allocate a separate identity for each test.
-/
namespace VerifierLift.Orbit
noncomputable section
open scoped Classical
open Equiv
variable {I : Type} [Fintype I] [DecidableEq I]

/-- An oblique projection Q and a matrix M with QM=MQ=0 use disjoint
directions on both sides. -/
theorem separated (Q M : Sq I) (fixed : Q*Q=Q) (l : Q*M=0) (r : M*Q=0) :
    (Q+M).rank = Q.rank + M.rank := by
  let U := Q.mulVecLin
  let V := M.mulVecLin
  have uu (x : I → ℝ) : U (U x) = U x := by
    change (Q.mulVecLin.comp Q.mulVecLin) x = _
    rw [← Matrix.mulVecLin_mul,fixed]
  have uv (x : I → ℝ) : U (V x) = 0 := by
    change (Q.mulVecLin.comp M.mulVecLin) x = _
    rw [← Matrix.mulVecLin_mul,l,Matrix.mulVecLin_zero];rfl
  have vu (x : I → ℝ) : V (U x) = 0 := by
    change (M.mulVecLin.comp Q.mulVecLin) x = _
    rw [← Matrix.mulVecLin_mul,r,Matrix.mulVecLin_zero];rfl
  have inf : LinearMap.range U ⊓ LinearMap.range V = ⊥ := by
    refine eq_bot_iff.mpr ?_
    rintro x ⟨⟨a,rfl⟩,⟨b,e⟩⟩
    rw [Submodule.mem_bot,← uu a,← e,uv]
  have sup : LinearMap.range (U+V) = LinearMap.range U ⊔ LinearMap.range V := by
    apply le_antisymm (LinearMap.range_add_le _ _)
    refine sup_le ?_ ?_
    · rintro _ ⟨a,rfl⟩
      exact ⟨U a,by rw [LinearMap.add_apply,uu,vu,add_zero]⟩
    · rintro _ ⟨a,rfl⟩
      exact ⟨a-U a,by rw [LinearMap.add_apply,map_sub,map_sub,uu,vu,sub_self,zero_add,sub_zero]⟩
  have h := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range U) (LinearMap.range V)
  rw [← sup,inf,finrank_bot,add_zero] at h
  rw [Matrix.rank,Matrix.mulVecLin_add]
  exact h

/-- X is the closed-prefix table, J its invertible completion, c the
target permutation. Q is the unchanged part of the intended projection.
The data below can be verified without passing a proposed permutation
to an oracle for the right answer. -/
structure Frame (I : Type) [Fintype I] [DecidableEq I] where
  X : Sq I
  J : Sq I
  unitJ : IsUnit J.det
  c : Perm I
  Q : Sq I
  close : X-permM c*X=1-Q
  pin : Q*Q=Q
  kill : X*Q=0

namespace Frame
variable (b : Frame I)

def Allowed (p : Perm I) : Prop :=
  permM p*b.J - b.J = permM p*b.X - b.X ∧ b.Q*permM p=b.Q

def D (p : Perm I) := b.X - permM p*b.X

theorem difference {p r : Perm I} (hp : b.Allowed p) (hr : b.Allowed r) :
    (permM p*b.X-permM r*b.X).rank = length (r*p⁻¹) := by
  have e : permM p*b.X-permM r*b.X = (permM p - permM r)*b.J := by
    rw [Matrix.sub_mul]
    calc
      _ = (permM p*b.X - b.X) - (permM r*b.X - b.X) := by abel
      _ = _ := by rw [← hp.1,← hr.1];abel
  rw [e,Matrix.rank_mul_eq_left_of_isUnit_det _ _ b.unitJ,pair_rank]

theorem identity : b.Allowed 1 := by simp [Allowed]

theorem second {p : Perm I} (hp : b.Allowed p) : (b.D p).rank = length p := by
  simpa [D] using b.difference b.identity hp

theorem target (hc : b.Allowed b.c) :
    b.Q.rank + length b.c = Fintype.card I := by
  have e : b.Q + b.D b.c = 1 := by rw [D,b.close,add_sub_cancel]
  have g : b.Q * b.D b.c=0 := by
    rw [D,b.close,Matrix.mul_sub,Matrix.mul_one,b.pin,sub_self]
  have h : b.D b.c * b.Q=0 := by
    rw [D,b.close,Matrix.sub_mul,Matrix.one_mul,b.pin,sub_self]
  have t := separated _ _ b.pin g h
  rw [e,Matrix.rank_one,b.second hc] at t
  exact t.symm

theorem first (hc : b.Allowed b.c) {p : Perm I} (hp : b.Allowed p) :
    (1-b.D p).rank = b.Q.rank + length (b.c*p⁻¹) := by
  let M := permM p*b.X - permM b.c*b.X
  have e : 1-b.D p = b.Q+M := by
    unfold M D
    calc
      _ = 1 - (b.X-permM b.c*b.X) + (permM p*b.X-permM b.c*b.X) := by abel
      _ = _ := by rw [b.close,sub_sub_cancel]
  have l : b.Q*M=0 := by
    unfold M
    rw [Matrix.mul_sub,← Matrix.mul_assoc,← Matrix.mul_assoc,hp.2,hc.2,sub_self]
  have r : M*b.Q=0 := by
    unfold M
    rw [Matrix.sub_mul,Matrix.mul_assoc,Matrix.mul_assoc,b.kill,Matrix.mul_zero,
      Matrix.mul_zero,sub_self]
  rw [e,separated _ _ b.pin l r,b.difference hp hc]

def extra (p : Perm I) := (b.D p*(1-b.D p)).rank

theorem charges (hc : b.Allowed b.c) {p : Perm I} (hp : b.Allowed p) :
    b.extra p + length b.c = length p + length (b.c*p⁻¹) ∧
    Even (b.extra p) ∧
    (b.extra p=0 ↔ b.D p*b.D p=b.D p) := by
  have h := DefectBill.overlap (b.D p)
  rw [b.first hc hp,b.second hp] at h
  have t := b.target hc
  have d : b.extra p + length b.c = length p + length (b.c*p⁻¹) := by
    unfold extra
    omega
  refine ⟨d,parity p b.c d,?_⟩
  rw [extra,DefectBill.zero_rank,Matrix.mul_sub,Matrix.mul_one,sub_eq_zero,eq_comm]

/-- Among proposals with the full distance, the target alone can pay
the diagonal total with exact errors. Any other pays at least 2 more. -/
theorem full (hc : b.Allowed b.c) {p : Perm I} (hp : b.Allowed p)
    (one : length p=length b.c) :
    b.extra p = length (b.c*p⁻¹) ∧
    (b.extra p=0 ↔ p=b.c) ∧ (p≠b.c → 2 ≤ b.extra p) := by
  obtain ⟨d,⟨g,ge⟩,_⟩ := b.charges hc hp
  have e : b.extra p = length (b.c*p⁻¹) := by omega
  have iff' : b.extra p=0 ↔ p=b.c := by
    rw [e,zero_iff,mul_inv_eq_one,eq_comm]
  exact ⟨e,iff',fun ne => by have nz := mt iff'.mp ne;omega⟩

end Frame
end
end VerifierLift.Orbit
