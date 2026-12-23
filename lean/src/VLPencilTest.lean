import VLPencil

/-! Postprocess a three-slice test with integral entries 0,±1.
The reader and both postprocessors are fixed across every individual
piece paid in either bill. Only the summed error is constrained. -/
namespace VerifierLift.Pencil
noncomputable section
open scoped Classical
open VerifierLift.Orbit (Sq Thin observe observe_grid observe_err)
variable {I J Y W : Type} [Fintype J] [Fintype Y]

def transpose (p : Test I W J) : Test I W J where
  read := {toFun := fun T => (p.read T).transpose
           map_zero' := by simp
           map_add' := by intros;simp}
  scale := p.scale
  delta := p.delta
  cap := fun h => (Matrix.rank_transpose _).trans_le (p.cap h)
  grid := fun h i j => p.grid h j i
  tiny := fun pos h i j => p.tiny pos h j i

def project (p : Test I W J) (r : Y → J) (V : Matrix J Y ℝ)
    (h : ∀ i j, Thin (V i j)) (nonneg : 0≤p.delta) : Test I W Y where
  read := (observe r V).comp p.read
  scale := p.scale
  delta := Fintype.card J * p.delta
  cap := fun h =>
    (Matrix.rank_mul_le_left _ V).trans ((Matrix.rank_submatrix_le _ r id).trans (p.cap h))
  grid := fun good i j => observe_grid h (p.grid good) i j
  tiny := by
    intro e T pos tiny i j
    rw [mul_assoc]
    exact observe_err h (mul_nonneg nonneg pos) (p.tiny pos tiny) i j

def compress (p : Test I W J) (L R : Sq J)
    (l : ∀ i j, Thin (L i j)) (r : ∀ i j, Thin (R i j))
    (nonneg : 0≤p.delta) : Test I W J :=
  project (transpose (project (transpose p) id L.transpose (fun i j => l j i) nonneg))
    id R r (mul_nonneg (Nat.cast_nonneg _) nonneg)

theorem measured (p : Test I W J) (L R : Sq J)
    (l : ∀ i j, Thin (L i j)) (r : ∀ i j, Thin (R i j))
    (nonneg : 0≤p.delta) (T : Tensor I W) :
    (compress p L R l r nonneg).read T = L*p.read T*R := by
  change ((p.read T).transpose*L.transpose).transpose*R = _
  rw [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.transpose_transpose]

def Extract (A : Sq J) (Y : Type) [Fintype Y] [DecidableEq Y] :=
  ∃ (r : Y → J) (V : Matrix J Y ℝ), A.submatrix r id * V = 1 ∧
    ∀ i j, Thin (V i j)

variable [DecidableEq Y] [Fintype I] [DecidableEq I]

theorem from_extraction {T : Tensor I Tri} {B C : Sq I}
    (h : T a=1) (l : T b=B) (m : T c-T a=C)
    (hb : ∀ i j, Thin (B i j)) (hc : ∀ i j, Thin (C i j))
    (e : Extract (Matrix.fromBlocks (1 : Sq (I ⊕ I)) 0 0 (B*C-C*B)) Y) :
    ∃ p : Test I Tri Y, p.read T=1 ∧ p.scale=2 ∧
      p.delta = 2*(3*(Fintype.card I : ℝ))^3 := by
  obtain ⟨f,g⟩ := narrow hb hc
  have nn : 0 ≤ (test I).delta := by change (0:ℝ)≤2;norm_num
  let o := compress (test I) (left B C) (right B C) f g nn
  have pos : 0≤o.delta :=
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) nn)
  obtain ⟨r,V,id',thin⟩ := e
  refine ⟨project o r V thin pos,?_,rfl,?_⟩
  · change (o.read T).submatrix r id * V = _
    have val : o.read T = _ := measured (test I) _ _ f g nn T
    rwa [val,diagonal T B C h l m]
  · change (Fintype.card (Size I):ℝ) * (Fintype.card (Size I) *
      (Fintype.card (Size I) * 2)) = _
    simp only [Size,Fintype.card_sum,Nat.cast_add]
    ring

/-- A sufficient height, chosen for the joint error bound. -/
def Safe (n q : ℕ) := 4*(3*n)^4 ≤ 2^q

theorem costs {T : Tensor I Tri} {q : ℕ} (p : Test I Tri Y)
    (id' : p.read T=1) (scale : p.scale=2) (delta : p.delta=2*(3*(Fintype.card I:ℝ))^3)
    (limit : Fintype.card Y ≤ 3*Fintype.card I) (ok : Safe (Fintype.card I) q)
    (u : Joint T) (hu : u.precise q) :
    q*Fintype.card Y ≤ 2*u.cost q := by
  by_cases hi : 0 < Fintype.card I
  · let d : ℝ := 2*(3*(Fintype.card I:ℝ))^3*(1/2^q)
    have pos : 0 < d := by unfold d;positivity
    have win : (∑ _ : Y, d) ≤ 1/2 := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      have l : (Fintype.card Y:ℝ) ≤ 3*Fintype.card I := by exact_mod_cast limit
      have h : (4:ℝ)*(3*(Fintype.card I:ℝ))^4 ≤ 2^q := by unfold Safe at ok;exact_mod_cast ok
      refine (mul_le_mul_of_nonneg_right l pos.le).trans ?_
      unfold d
      rw [← mul_assoc,← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
      exact (show _ = (4:ℝ)*(3*(Fintype.card I:ℝ))^4 by ring).trans_le h
    have e := p.row_lower id' u hu (fun _ => d) (fun _ => pos) win
      (fun i j => by unfold d;rw [← delta];exact p.tiny (by positivity) hu.2 i j)
    rwa [scale] at e
  · have z : Fintype.card Y=0 := by omega
    simp [z]

end
end VerifierLift.Pencil
