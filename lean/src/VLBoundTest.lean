import VLBoxInverse

/-! Allow larger integer duals, without changing the price definition.
The amplification factor is charged once in the joint error bound. -/
namespace VerifierLift.Lattice
noncomputable section
open scoped Classical
open VerifierLift.Orbit (Sq Thin observe)
open Pencil (Tri Size)
open Matrix (fromBlocks)
variable {I J Y W Z : Type} [Fintype I] [Fintype J] [Fintype Y] [Fintype Z] {H : ℕ}

def Dual (A : Sq J) (Y : Type) [Fintype Y] [DecidableEq Y] (H : ℕ) :=
  ∃ (r : Y → J) (V : Matrix J Y ℝ), A.submatrix r id * V = 1 ∧
    ∀ i j, Coeff H (V i j)

omit [Fintype Y] in
theorem grid {r : Y → J} {V : Matrix J Y ℝ} (hv : ∀ i j, Coeff H (V i j))
    {s t : ℝ} {M : Sq J} (h : ∀ i j, Grid s t (M i j)) (i j : Y) :
    Grid s t (observe r V M i j) := by
  change Grid s t ((M.submatrix r id * V) i j)
  rw [Matrix.mul_apply]
  have g (k : J) : Grid s t (M.submatrix r id i k * V k j) := by
    obtain ⟨u,hu⟩ := h (r i) k
    obtain ⟨v,eq⟩ := (hv k j).1
    refine ⟨u*v,?_⟩
    change s * (M (r i) k * V k j) = _
    rw [← mul_assoc,hu,eq,Int.cast_mul,mul_assoc]
  choose z hz using g
  exact ⟨∑ k, z k,by rw [Finset.mul_sum,Int.cast_sum,Finset.mul_sum];simp_rw [hz]⟩

omit [Fintype Y] in
theorem err {r : Y → J} {V : Matrix J Y ℝ} (hv : ∀ i j, Coeff H (V i j))
    {e : ℝ} {M : Sq J} (h : ∀ i j, |M i j| ≤ e) (i j : Y) :
    |observe r V M i j| ≤ (Fintype.card J:ℝ)*(H*e) := by
  change |(M.submatrix r id * V) i j| ≤ _
  rw [Matrix.mul_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have g (k : J) : |M.submatrix r id i k * V k j| ≤ H*e := by
    rw [abs_mul,mul_comm]
    exact mul_le_mul (hv _ _).2 (h _ _) (abs_nonneg _) (Nat.cast_nonneg _)
  exact (Finset.sum_le_sum (fun k _ => g k)).trans_eq (by simp [nsmul_eq_mul])

def projected (p : Test I W J) (r : Y → J) (V : Matrix J Y ℝ)
    (hv : ∀ i j, Coeff H (V i j)) : Test I W Y where
  read := (observe r V).comp p.read
  scale := p.scale
  delta := Fintype.card J * (H*p.delta)
  cap := fun h =>
    (Matrix.rank_mul_le_left _ V).trans ((Matrix.rank_submatrix_le _ r id).trans (p.cap h))
  grid := fun good i j => grid hv (p.grid good) i j
  tiny := by
    intro e T pos tiny i j
    rw [mul_assoc,mul_assoc]
    exact err hv (p.tiny pos tiny) i j

variable [DecidableEq Y] [DecidableEq Z]

theorem extend {R : Sq I} (h : Dual R Y H) (hH : 1≤H) :
    Dual (fromBlocks (1 : Sq Z) 0 0 R) (Z ⊕ Y) H := by
  obtain ⟨r,V,eq,slim⟩ := h
  let f : Z ⊕ Y → Z ⊕ I := Sum.map id r
  let L : Matrix (Z ⊕ I) (Z ⊕ Y) ℝ := fromBlocks 1 0 0 V
  have blk : (fromBlocks (1 : Sq Z) 0 0 R).submatrix f id =
      fromBlocks (1 : Sq Z) 0 0 (R.submatrix r id) := by
    ext (i|i) (j|j) <;> rfl
  refine ⟨f,L,?_,?_⟩
  · rw [blk]
    unfold L
    rw [Matrix.fromBlocks_multiply,eq]
    simp [Matrix.fromBlocks_one]
  · rintro (i|i) (j|j)
    · change Coeff H ((1 : Sq Z) i j)
      rw [Matrix.one_apply];split
      · exact one hH
      · exact zero _
    · exact zero _
    · exact zero _
    · exact slim _ _

variable [DecidableEq I]
theorem detected {T : Tensor I Tri} {B C : Sq I}
    (h : T Pencil.a=1) (l : T Pencil.b=B) (m : T Pencil.c-T Pencil.a=C)
    (hb : ∀ i j, Thin (B i j)) (hc : ∀ i j, Thin (C i j))
    (e : Dual (fromBlocks (1 : Sq (I ⊕ I)) 0 0 (B*C-C*B)) Y H) :
    ∃ p : Test I Tri Y, p.read T=1 ∧ p.scale=2 ∧
      p.delta = 2*(3*(Fintype.card I : ℝ))^3*H := by
  obtain ⟨f,g⟩ := Pencil.narrow hb hc
  have nn : 0 ≤ (Pencil.test I).delta := by change (0:ℝ)≤2;norm_num
  let o := Pencil.compress (Pencil.test I) (Pencil.left B C) (Pencil.right B C) f g nn
  obtain ⟨r,V,id',hv⟩ := e
  refine ⟨projected o r V hv,?_,rfl,?_⟩
  · change (o.read T).submatrix r id * V = _
    have val : o.read T = _ := Pencil.measured (Pencil.test I) _ _ f g nn T
    rwa [val,Pencil.diagonal T B C h l m]
  · change (Fintype.card (Size I):ℝ) * (H*(Fintype.card (Size I) *
      (Fintype.card (Size I) * 2))) = _
    simp only [Size,Fintype.card_sum,Nat.cast_add]
    ring

def Safe (m H q : ℕ) := 4*(3*m)^4*H ≤ 2^q

omit [DecidableEq I] in
theorem costs {T : Tensor I Tri} {q : ℕ} (p : Test I Tri Y)
    (id' : p.read T=1) (scale : p.scale=2) (delta : p.delta=2*(3*(Fintype.card I:ℝ))^3*H)
    (limit : Fintype.card Y ≤ 3*Fintype.card I) (hH : 1≤H) (ok : Safe (Fintype.card I) H q)
    (u : Joint T) (hu : u.precise q) : q*Fintype.card Y ≤ 2*u.cost q := by
  by_cases hi : 0 < Fintype.card I
  · let d : ℝ := 2*(3*(Fintype.card I:ℝ))^3*H*(1/2^q)
    have pos : 0 < d := by unfold d;positivity
    have win : (∑ _ : Y, d) ≤ 1/2 := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      have l : (Fintype.card Y:ℝ) ≤ 3*Fintype.card I := by exact_mod_cast limit
      have h : (4:ℝ)*(3*(Fintype.card I:ℝ))^4*H ≤ 2^q := by unfold Safe at ok;exact_mod_cast ok
      refine (mul_le_mul_of_nonneg_right l pos.le).trans ?_
      unfold d
      rw [← mul_assoc,← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
      exact (show _ = (4:ℝ)*(3*(Fintype.card I:ℝ))^4*H by ring).trans_le h
    have e := p.row_lower id' u hu (fun _ => d) (fun _ => pos) win
      (fun i j => by unfold d;rw [← delta];exact p.tiny (by positivity) hu.2 i j)
    rwa [scale] at e
  · have z : Fintype.card Y=0 := by omega
    simp [z]

end
end VerifierLift.Lattice
