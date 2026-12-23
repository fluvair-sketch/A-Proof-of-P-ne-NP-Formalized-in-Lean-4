import VLIndependent
import VLSeven

/-!
Full three-slice Koszul test with no coordinates discarded up front.
The third slice is read after subtracting the first to permit a
unipotent data slice. This single linear map applies to both bills.
-/
namespace VerifierLift.Pencil
noncomputable section
open scoped Classical
open PNP
open Matrix (fromBlocks)
open VerifierLift.Orbit (Sq Thin)
variable {I : Type}

abbrev Tri := Choice Unit
def a : Tri := .inl false
def b : Tri := .inl true
def c : Tri := .inr ()

abbrev Size (I : Type) := (I ⊕ I) ⊕ I
def phase : Size I → Fin 3
  | .inl (.inl _) => 0
  | .inl (.inr _) => 1
  | .inr _ => 2
def atPort : Size I → I
  | .inl (.inl i) => i
  | .inl (.inr i) => i
  | .inr i => i

def upper (B C : Sq I) : Matrix (I ⊕ I) I ℝ :=
  Matrix.of fun i j => Sum.elim (fun k => B k j) (fun k => C k j) i
def lower (B C : Sq I) : Matrix I (I ⊕ I) ℝ :=
  Matrix.of fun i => Sum.elim (C i) (fun j => -B i j)

def image (T : Tensor I Tri) : Sq (Size I) :=
  fromBlocks (fromBlocks (T a) 0 0 (T a)) (upper (T b) (T c - T a))
    (lower (T b) (T c - T a)) 0

theorem entry (T : Tensor I Tri) (i j : Size I) :
    image T i j = cell (phase i) (phase j)
      (T a (atPort i) (atPort j)) (T b (atPort i) (atPort j))
      (T c (atPort i) (atPort j) - T a (atPort i) (atPort j)) := by
  rcases i with (i|i)|i <;> rcases j with (j|j)|j <;>
    norm_num [image,phase,atPort,cell,upper,lower]

def read : Tensor I Tri →+ Sq (Size I) where
  toFun := image
  map_zero' := by
    ext i j
    rw [entry];simp [cell]
  map_add' T U := by
    ext i j
    simp only [entry, Pi.add_apply,Matrix.add_apply,cell]
    split_ifs <;> ring

theorem read_at (T : Tensor I Tri) (i j : Size I) :
    read T i j = cell (phase i) (phase j)
      (T a (atPort i) (atPort j)) (T b (atPort i) (atPort j))
      (T c (atPort i) (atPort j) - T a (atPort i) (atPort j)) := entry T i j

private theorem homogeneous (i j : Fin 3) (x y z r : ℝ) :
    cell i j (r*x) (r*y) (r*z) = r * cell i j x y z := by
  unfold cell
  split_ifs <;> ring

private theorem two (x y z : ℝ) :
    ∃ l r s t : Fin 3 → ℝ, ∀ i j, cell i j x y z=l i*r j+s i*t j := by
  by_cases hx : x=0
  · subst x
    refine ⟨fun i => if i=0 then y else if i=1 then z else 0, fun j => if j=2 then 1 else 0,
      fun i => if i=2 then 1 else 0,fun j => if j=0 then z else if j=1 then -y else 0,?_⟩
    intro i j; fin_cases i <;> fin_cases j <;> norm_num [cell]
  · refine ⟨fun i => if i=0 then x else if i=1 then 0 else z,
      fun j => if j=0 then 1 else if j=1 then 0 else y/x,
      fun i => if i=0 then 0 else if i=1 then x else -y,
      fun j => if j=0 then 0 else if j=1 then 1 else z/x,?_⟩
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [cell,mul_div_cancel₀ _ hx]
    simp only [← mul_div_assoc]
    ring

variable [Fintype I]

theorem pure_rank (x y : I → ℝ) (z : Tri → ℝ) :
    (read (pureT x y z)).rank ≤ 2 := by
  obtain ⟨l,r,s,t,eq⟩ := two (z a) (z b) (z c-z a)
  let L (u : Fin 3 → ℝ) := fun i : Size I => x (atPort i)*u (phase i)
  let R (u : Fin 3 → ℝ) := fun i : Size I => y (atPort i)*u (phase i)
  have e : read (pureT x y z) = Matrix.vecMulVec (L l) (R r) + Matrix.vecMulVec (L s) (R t) := by
    ext i j
    simp only [read_at,pureT,Matrix.of_apply,← mul_sub,homogeneous,eq,L,R,
      Matrix.add_apply,Matrix.vecMulVec_apply]
    ring
  rw [e]
  exact (Determinant.rank_add_le _ _).trans
    (Nat.add_le_add (Matrix.rank_vecMulVec_le _ _) (Matrix.rank_vecMulVec_le _ _))

def test (I : Type) [Fintype I] : Test I Tri (Size I) where
  read := read
  scale := 2
  delta := 2
  cap := by
    rintro T n ⟨x,y,z,rfl⟩
    rw [map_sum]
    exact (Determinant.rank_sum_le _ _).trans
      ((Finset.sum_le_sum (fun i _ => pure_rank (x i) (y i) (z i))).trans (by simp [Nat.mul_comm]))
  grid := by
    intro s t T h i j
    rw [read_at,cell]
    split_ifs <;> first | exact h _ _ _ | exact (h _ _ _).sub (h _ _ _) |
      exact (h _ _ _).neg | exact grid_zero _ _
  tiny := by
    intro e T pos h i j
    rw [read_at,cell]
    have one (u) : |T u (atPort i) (atPort j)| ≤ 2*e := by linarith only [h u (atPort i) (atPort j),pos]
    split_ifs <;> first | exact one _ | rw [abs_zero];positivity | rw [abs_neg];exact one _ |
      exact (abs_sub _ _).trans ((add_le_add (h _ _ _) (h _ _ _)).trans_eq (two_mul e).symm)

theorem schur (B C : Sq I) :
    -(lower B C * upper B C) = B*C-C*B := by
  ext i j
  simp only [Matrix.neg_apply,Matrix.mul_apply,Matrix.sub_apply,Fintype.sum_sum_type,
    upper,lower,Matrix.of_apply,Sum.elim_inl,Sum.elim_inr,neg_mul,Finset.sum_neg_distrib]
  ring

variable [DecidableEq I]
def left (B C : Sq I) : Sq (Size I) := fromBlocks 1 0 (-(lower B C)) 1
def right (B C : Sq I) : Sq (Size I) := fromBlocks 1 (-(upper B C)) 0 1

theorem diagonal (T : Tensor I Tri) (B C : Sq I) (h : T a=1) (l : T b=B) (m : T c-T a=C) :
    left B C * (test I).read T * right B C =
      fromBlocks (1 : Sq (I ⊕ I)) 0 0 (B*C-C*B) := by
  change left B C * image T * right B C = _
  rw [image,l,m,h,Matrix.fromBlocks_one,left,right,Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply]
  simp only [Matrix.one_mul,Matrix.zero_mul,Matrix.mul_zero,Matrix.mul_one,zero_add,add_zero,
    neg_add_cancel,Matrix.neg_mul,schur]
 
omit [Fintype I] in
theorem narrow {B C : Sq I} (hb : ∀ i j, Thin (B i j)) (hc : ∀ i j, Thin (C i j)) :
    (∀ i j, Thin (left B C i j)) ∧ (∀ i j, Thin (right B C i j)) := by
  have neg {u} (t : Thin u) : Thin (-u) := by
    rcases t with e|e|e <;> simp [Thin,e]
  have zero : Thin 0 := Or.inl rfl
  have unit {Y : Type} [DecidableEq Y] (i j : Y) : Thin ((1 : Sq Y) i j) := by
    rw [Matrix.one_apply];split <;> simp [Thin]
  constructor
  · rintro (i|i) (j|j)
    · exact unit _ _
    · exact zero
    · cases j with
      | inl j => exact neg (hc i j)
      | inr j => exact neg (neg (hb i j))
    · exact unit _ _
  · rintro (i|i) (j|j)
    · exact unit _ _
    · cases i with
      | inl i => exact neg (hb i j)
      | inr i => exact neg (hc i j)
    · exact zero
    · exact unit _ _

end
end VerifierLift.Pencil
