import VLShear

/-!
The commutator is two copies of -R in opposite off-diagonal blocks.
A single bounded right inverse of a row basis of R supplies both
complementary blocks. Extraction does not assume additivity of CP rank.
-/
namespace VerifierLift.Pencil
noncomputable section
open scoped Classical
open Matrix (fromBlocks)
open VerifierLift.Orbit (Sq Thin Slender)
variable {I D Y Z : Type} [DecidableEq D] [DecidableEq I] [Fintype I] [Fintype D]
  [DecidableEq Y] [Fintype Y] [DecidableEq Z] [Fintype Z]

omit [DecidableEq I] in
theorem extend {R : Sq I} (h : Extract R Y) :
    Extract (fromBlocks (1 : Sq Z) 0 0 R) (Z ⊕ Y) := by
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
    · change Thin ((1 : Sq Z) i j)
      rw [Matrix.one_apply];split <;> simp [Thin]
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact slim _ _

def bracket (D : Type) [Fintype D] [DecidableEq D] (R : Sq I) : Sq (Port D I) :=
  pin D I * twist D R - twist D R * pin D I

theorem pin_row (A : Sq (Port D I)) (i j : Port D I) :
    (pin D I*A) i j = if head i then A i j else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · by_cases h : head i <;> simp [pin,h]
  · intro k _ ne
    simp [pin,Ne.symm ne]

theorem pin_col (A : Sq (Port D I)) (i j : Port D I) :
    (A*pin D I) i j = if head j then A i j else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · by_cases h : head j <;> simp [pin,h]
  · intro k _ ne
    simp [pin,ne]

theorem at_pair (R : Sq I) (k j : I) (s t : Bool) :
    bracket D R (.inr (k,s)) (.inr (j,t)) = if s=t then 0 else -R k j := by
  rw [bracket,Matrix.sub_apply,pin_row,pin_col]
  cases s <;> cases t <;> simp [head,twist]

abbrev Dual (R : Sq I) := Fin R.rank × Bool

theorem extract {R : Sq I} (h : Slender R) : Extract (bracket D R) (Dual R) := by
  obtain ⟨r,V,eq,slim⟩ := h
  let f := fun i : Dual R => (Sum.inr (r i.1,i.2) : Port D I)
  let W : Matrix (Port D I) (Dual R) ℝ := Matrix.of fun k j =>
    match k with
    | .inl _ => 0
    | .inr (n,t) => if t=j.2 then 0 else -V n j.1
  have value (i j : Fin R.rank) :
      (∑ k, R (r i) k * V k j) = if i=j then 1 else 0 := by
    have t : (R.submatrix r id * V) i j = (1 : Sq (Fin R.rank)) i j := by rw [eq]
    rw [Matrix.mul_apply,Matrix.one_apply] at t
    exact t
  refine ⟨f,W,?_,?_⟩
  · ext ⟨i,s⟩ ⟨j,t⟩
    rw [Matrix.mul_apply,Fintype.sum_sum_type,Matrix.one_apply]
    cases s <;> cases t <;>
      simp [Fintype.sum_prod_type,W,f,at_pair,value]
  · rintro (k|⟨k,t⟩) ⟨j,s⟩
    · exact Or.inl rfl
    change Thin (if t=s then 0 else -V k j)
    split
    · exact Or.inl rfl
    · rcases slim k j with e|e|e <;> simp [Thin,e]

abbrev Output (D : Type) (R : Sq I) := (Port D I ⊕ Port D I) ⊕ Dual R

omit [DecidableEq D] [DecidableEq I] in
theorem output_size (R : Sq I) :
    Fintype.card (Output D R) = 2*(Fintype.card (Port D I)+R.rank) := by
  simp only [Output,Dual,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
  omega

omit [DecidableEq D] [DecidableEq I] in
theorem output_limit (R : Sq I) :
    Fintype.card (Output D R) ≤ 3*Fintype.card (Port D I) := by
  rw [output_size]
  have h := Matrix.rank_le_card_width R
  simp only [Port,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool]
  omega

theorem detected {R : Sq I} (h : Slender R) (tiny : ∀ i j, Thin (R i j)) :
    ∃ p : Test (Port D I) Tri (Output D R), p.read (encode D R)=1 ∧ p.scale=2 ∧
      p.delta = 2*(3*(Fintype.card (Port D I) : ℝ))^3 := by
  obtain ⟨a',b',c'⟩ := marks (D:=D) R
  exact from_extraction a' b' c' (thin_pin D I) (thin_twist tiny)
    (extend (extract (D:=D) h))

theorem exact_ranks {R : Sq I} (h : Slender R) (tiny : ∀ i j, Thin (R i j)) :
    IsLeast {m | Width (encode D R) m} (Fintype.card (Port D I)+R.rank) ∧
    ∀ q, Safe (Fintype.card (Port D I)) q →
      IsLeast {m | Pay (encode D R) q m} (q*(Fintype.card (Port D I)+R.rank)) := by
  obtain ⟨w,u,_,_,pay⟩ := exhibit (D:=D) tiny
  obtain ⟨p,id',scale,delta⟩ := detected (D:=D) h tiny
  constructor
  · refine ⟨w,fun r hr => ?_⟩
    have l := p.cap hr
    rw [id',Matrix.rank_one,scale,output_size] at l
    exact Nat.le_of_mul_le_mul_left l (by decide)
  intro q ok
  refine ⟨⟨u,(pay q).1,(pay q).2.2.2⟩,?_⟩
  rintro m ⟨v,f,rfl⟩
  have lo := costs p id' scale delta (output_limit _) ok v f
  rw [output_size,mul_left_comm] at lo
  exact Nat.le_of_mul_le_mul_left lo (by decide)

end
end VerifierLift.Pencil
