import VLPencilTest
import LiftSplit

/-!
A full-rank data slice for an arbitrary square discrepancy matrix R.
The nilpotent part sends (u,v) to (R(u-v),R(u-v)). No entry of
the slice needs the rank, a full witness search, or a matrix product.
-/
namespace VerifierLift.Pencil
noncomputable section
open scoped Classical
open VerifierLift.Orbit (Sq Thin)
variable {I D : Type} [DecidableEq D] [DecidableEq I]

def twist (D : Type) (R : Sq I) : Sq (Port D I) :=
  Matrix.of fun i j =>
    match i,j with
    | .inr (k,_), .inr (m,s) => if s then -R k m else R k m
    | _,_ => 0

def base (D I : Type) [DecidableEq D] [DecidableEq I] : Tensor (Port D I) Tri
  | .inl false => 1
  | .inl true => pin D I
  | .inr _ => 1

def extra (D : Type) (R : Sq I) : Tensor (Port D I) Tri
  | .inl _ => 0
  | .inr _ => twist D R

def encode (D : Type) [DecidableEq D] (R : Sq I) := base D I + extra D R

theorem marks (R : Sq I) :
    encode D R a=1 ∧ encode D R b=pin D I ∧
    encode D R c-encode D R a=twist D R := by
  simp [encode,base,extra,a,b,c]

theorem thin_pin (D I : Type) [DecidableEq D] [DecidableEq I] (i j : Port D I) :
    Thin (pin D I i j) := by
  rw [pin,Matrix.of_apply]
  split <;> simp [Thin]

omit [DecidableEq D] [DecidableEq I] in
theorem thin_twist {R : Sq I} (h : ∀ i j, Thin (R i j)) (i j : Port D I) :
    Thin (twist D R i j) := by
  rcases i with i|⟨i,s⟩ <;> rcases j with j|⟨j,t⟩
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inl rfl
  cases t
  · exact h i j
  · change Thin (-R i j)
    rcases h i j with e|e|e <;> simp [Thin,e]

theorem grid_of_thin {r : ℝ} (h : Thin r) : Grid 1 1 r := by
  rcases h with e|e|e
  · rw [e];exact grid_zero _ _
  · exact ⟨1,by simp [e]⟩
  · exact ⟨-1,by simp [e]⟩

theorem base_grid : OnGrid 1 1 (base D I) := by
  intro z i j
  apply grid_of_thin
  rcases z with (_|_)|_
  · rw [base,Matrix.one_apply];split <;> simp [Thin]
  · exact thin_pin _ _ _ _
  · rw [base,Matrix.one_apply];split <;> simp [Thin]

omit [DecidableEq D] [DecidableEq I] in
theorem extra_grid {R : Sq I} (h : ∀ i j, Thin (R i j)) : OnGrid 1 1 (extra D R) := by
  intro z i j
  cases z
  · exact grid_zero _ _
  · exact grid_of_thin (thin_twist h i j)

variable [Fintype D] [Fintype I]
omit [DecidableEq D] [DecidableEq I] in
theorem square_zero (R : Sq I) : twist D R * twist D R=0 := by
  ext i j
  rcases i with i|⟨i,s⟩ <;> rcases j with j|⟨j,t⟩ <;>
    simp [Matrix.mul_apply,Fintype.sum_sum_type,Fintype.sum_prod_type,twist]

theorem unipotent (R : Sq I) :
    encode D R c * (1-twist D R)=1 ∧
    (encode D R c).rank=Fintype.card (Port D I) := by
  have e : encode D R c*(1-twist D R)=1 := by
    change ((1 : Sq (Port D I))+twist D R)*(1-twist D R)=1
    rw [Matrix.mul_sub,Matrix.mul_one,Matrix.add_mul,Matrix.one_mul,square_zero,add_zero,
      add_sub_cancel_right]
  have floor := Matrix.rank_mul_le_left (encode D R c) (1-twist D R)
  rw [e,Matrix.rank_one] at floor
  exact ⟨e,le_antisymm (Matrix.rank_le_card_width _) floor⟩

theorem base_width :
    Width (base D I) (Fintype.card (Port D I)) := by
  apply Blocks.diag_width
  intro w i j ne
  rcases w with (_|_)|_ <;> simp [base,pin,ne]

omit [DecidableEq D] [DecidableEq I] [Fintype D] in
theorem extra_width (R : Sq I) : Width (extra D R) R.rank := by
  obtain ⟨L,U,h⟩ := Books.factors R
  let x := fun (k : Fin R.rank) (i : Port D I) =>
    Sum.elim (fun _ => (0:ℝ)) (fun z : I × Bool => L z.1 k) i
  let y := fun (k : Fin R.rank) (j : Port D I) =>
    Sum.elim (fun _ => (0:ℝ)) (fun z : I × Bool => if z.2 then -U k z.1 else U k z.1) j
  let z := fun (_ : Fin R.rank) (m : Tri) => Sum.elim (fun _ => (0:ℝ)) (fun _ => 1) m
  refine ⟨x,y,z,?_⟩
  funext m
  ext i j
  rw [Finset.sum_apply,Matrix.sum_apply]
  cases m
  · simp [extra,pureT,z]
  rcases i with i|⟨i,s⟩ <;> rcases j with j|⟨j,t⟩
  · simp [extra,twist,pureT,x]
  · simp [extra,twist,pureT,x]
  · simp [extra,twist,pureT,y]
  have e : (∑ k, L i k * U k j) = R i j := by rw [← Matrix.mul_apply,h]
  cases t <;> simp [extra,twist,pureT,x,y,z,e]

theorem exhibit {R : Sq I} (h : ∀ i j, Thin (R i j)) :
    Width (encode D R) (Fintype.card (Port D I)+R.rank) ∧
    ∃ u : Joint (encode D R), u.F=0 ∧ u.Z=extra D R ∧
      ∀ q, u.precise q ∧ u.first.price q=q*Fintype.card (Port D I) ∧
        u.second.price q=q*R.rank ∧ u.cost q=q*(Fintype.card (Port D I)+R.rank) :=
  ⟨base_width.add (extra_width _),exact_pair rfl base_width (extra_width _) base_grid (extra_grid h)⟩

end
end VerifierLift.Pencil
