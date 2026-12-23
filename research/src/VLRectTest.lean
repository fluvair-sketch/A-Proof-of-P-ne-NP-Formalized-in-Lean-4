import VLIntegerObs
import VLBatch
import VLWindow

/-!
A rank-one-preserving integer flattening on the four independent
ports. Neither side can choose a new test on individual summands.
-/
namespace VerifierLift.Zeta
noncomputable section
open PNP
open Batch (Four Charged)
variable {J I X W : Type}

structure Rect (I X W J : Type) where
  position : J → I
  channel : J → I
  rows : J → Obs X
  cols : J → Obs W

namespace Rect

def image (p : Rect I X W J) (T : Tensor I (X × W)) : Matrix J J ℝ :=
  Matrix.of fun i j => (p.cols j).fn (fun w =>
    (p.rows i).fn fun x => T (x,w) (p.position i) (p.channel j))

def read (p : Rect I X W J) : Tensor I (X × W) →+ Matrix J J ℝ where
  toFun := p.image
  map_zero' := by
    ext i j
    change (p.cols j).fn (fun _ => (p.rows i).fn 0) = 0
    rw [map_zero]
    exact map_zero (p.cols j).fn
  map_add' := by
    intro T U
    ext i j
    let r (M : Tensor I (X × W)) := fun (w : W) (x : X) =>
      M (x,w) (p.position i) (p.channel j)
    have eq (w) : (p.rows i).fn (r (T+U) w) =
        (p.rows i).fn (r T w) + (p.rows i).fn (r U w) :=
      map_add _ (r T w) (r U w)
    change (p.cols j).fn (fun w => (p.rows i).fn (r (T+U) w)) =
      (p.cols j).fn (fun w => (p.rows i).fn (r T w)) +
      (p.cols j).fn (fun w => (p.rows i).fn (r U w))
    simp_rw [eq]
    exact map_add (p.cols j).fn (fun w => (p.rows i).fn (r T w))
      (fun w => (p.rows i).fn (r U w))

theorem score (p : Rect I X W J) (T : Tensor I (X × W)) (i j : J) :
    p.read T i j = (p.cols j).fn (fun w =>
      (p.rows i).fn fun x => T (x,w) (p.position i) (p.channel j)) := rfl

theorem projection (p : Rect I X W J) (s : X → ℝ) (u v : I → ℝ) (w : W → ℝ) :
    p.read (pureT u v (fun z : X × W => s z.1 * w z.2)) =
      Matrix.vecMulVec (fun i => u (p.position i) * (p.rows i).fn s)
        (fun j => v (p.channel j) * (p.cols j).fn w) := by
  ext i j
  rw [score,Matrix.vecMulVec_apply]
  simp only [pureT,Matrix.of_apply]
  let a := u (p.position i) * v (p.channel j)
  have eq (b : W) :
      (p.rows i).fn (fun x => a * (s x * w b)) = (a * (p.rows i).fn s) * w b := by
    rw [Obs.scaled,Obs.scaled_right]
    ring
  change (p.cols j).fn (fun b => (p.rows i).fn (fun x => a * (s x * w b))) = _
  simp_rw [eq]
  rw [Obs.scaled]
  unfold a
  ring

theorem grid (p : Rect I X W J) {T : Tensor I (X × W)}
    {s t : ℝ} (h : OnGrid s t T) (i j) : Grid s t (p.read T i j) :=
  (p.cols j).grid (fun _ => (p.rows i).grid (fun _ => h _ _ _))

theorem amplify (p : Rect I X W J) {T : Tensor I (X × W)}
    {e : ℝ} (h : Tiny e T) (i j) :
    |p.read T i j| ≤ (p.cols j).mass * ((p.rows i).mass * e) :=
  (p.cols j).bound (fun _ => (p.rows i).bound (fun _ => h _ _ _))

variable [Fintype J] {T : Tensor I (X × W)} {r a b q : ℕ}

theorem cap (p : Rect I X W J) (h : Four T r) : (p.read T).rank ≤ r := by
  obtain ⟨s,u,v,w,rfl⟩ := h
  rw [map_sum]
  refine (Determinant.rank_sum_le _ _).trans ?_
  simp_rw [projection]
  exact (Finset.sum_le_sum (fun _ _ => Matrix.rank_vecMulVec_le _ _)).trans (by simp)

variable [DecidableEq J]

theorem floor (p : Rect I X W J) (id : p.read T = 1) (h : Four T r) : Fintype.card J ≤ r := by
  have le := p.cap h
  rwa [id,Matrix.rank_one] at le

def Safe (p : Rect I X W J) (q : ℕ) :=
  ∀ i j, (2 * Fintype.card J * (p.cols j).mass * (p.rows i).mass : ℕ) ≤ 2^q

theorem cost (p : Rect I X W J) (id : p.read T = 1) (safe : p.Safe q)
    (claim : Charged T q a b) : q * Fintype.card J ≤ a+b := by
  obtain ⟨u,hu,rfl,rfl,first,second⟩ := claim
  let both : (Fin u.first.count ⊕ Fin u.second.count) → Piece I (X × W) :=
    Sum.elim u.first.parts u.second.parts
  let C := fun i => p.read (both i).val
  let h := fun i => (both i).height
  let G := u.first.G + u.second.G
  let L := u.first.L + u.second.L
  have orig : T = (∑ i, (both i).val) + G + L := by
    have h := congrArg₂ (· + ·) u.first.eq u.second.eq
    rw [sub_add_sub_cancel,add_sub_cancel_right] at h
    refine h.trans ?_
    rw [Fintype.sum_sum_type]
    dsimp only [G,L,both,Sum.elim_inl,Sum.elim_inr]
    ac_rfl
  have all : (1 : Matrix J J ℝ) = (∑ i, C i) + p.read G + p.read L := by
    have eq := congrArg p.read orig
    rw [id,map_add,map_add,map_sum] at eq
    exact eq
  have clear (i) : Determinant.Dyadic (h i) (C i) := by
    intro j k
    obtain ⟨z,hz⟩ := p.grid (both i).clear j k
    rw [one_mul] at hz
    exact ⟨z,hz⟩
  have lattice : Determinant.Divisible q (p.read G) := by
    intro i j
    obtain ⟨z,hz⟩ := p.grid hu.1 i j
    rw [one_mul] at hz
    exact ⟨z,hz⟩
  by_cases non : Nonempty J
  · have sz : (0:ℝ) < Fintype.card J := by exact_mod_cast Fintype.card_pos
    have err (i j : J) : |p.read L i j| ≤ 1 / (2 * (Fintype.card J : ℝ)) := by
      refine (p.amplify hu.2 i j).trans ?_
      have bound : (2:ℝ) * Fintype.card J * (p.cols j).mass * (p.rows i).mass ≤ 2^q :=
        by exact_mod_cast safe i j
      rw [← mul_div_assoc,mul_one,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),
        one_mul]
      exact le_trans (by apply le_of_eq; ring) bound
    have win := Window.uniform (p.read L) (by positivity : (0:ℝ)<1/(2*(Fintype.card J:ℝ)))
      (by apply le_of_eq;field_simp) err
    have lo := WeightedDet.bound q h C _ _ clear lattice all win.1 win.2
    have width (i) : (C i).rank ≤ (both i).width := by
      apply p.cap
      cases i with
      | inl i => exact first i
      | inr i => exact second i
    refine lo.trans ?_
    calc
      _ ≤ ∑ i, (q+h i) * (both i).width :=
        Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (width i)
      _ = _ := by rw [Fintype.sum_sum_type];rfl
  · have z : IsEmpty J := not_nonempty_iff.mp non
    simp

end Rect
end
end VerifierLift.Zeta
