import PNP.Replay
import Mathlib.Tactic.FinCases

/-!
A three-slice Koszul matrix, with two rows and columns per passive
coordinate and six per selected pair. The same integral row operation
is applied to every summand of both bills. No complexity assumption.
-/
namespace VerifierLift
noncomputable section
open PNP
variable {D H W I : Type}

abbrev Port (D H : Type) := D ⊕ (H × Bool)
abbrev Rows (D H : Type) := (D × Bool) ⊕ (H × Fin 6)
abbrev Tensor (I W : Type) := W → Matrix I I ℝ

def pureT (x y : I → ℝ) (z : W → ℝ) : Tensor I W :=
  fun w => Matrix.of fun i j => x i * y j * z w

/-- Width is witnessed by actual real factors. A height restriction,
when used, applies to the whole piece, allowing cancellation inside it. -/
def Width (T : Tensor I W) (r : ℕ) : Prop :=
  ∃ (x y : Fin r → I → ℝ) (z : Fin r → W → ℝ),
    T = ∑ i, pureT (x i) (y i) (z i)

def layer : Rows D H → Fin 3
  | .inl (_,false) => 0
  | .inl (_,true) => 1
  | .inr (_,k) => if k.val < 2 then 0 else if k.val < 4 then 1 else 2

def address : Rows D H → Port D H
  | .inl (d,_) => .inl d
  | .inr (h,k) => .inr (h,decide (k.val % 2 = 1))

/-- The scalar block [[a,0,b],[0,a,c],[c,-b,0]]. -/
def cell (i j : Fin 3) (a b c : ℝ) : ℝ :=
  if i = 0 then (if j = 0 then a else if j = 1 then 0 else b)
  else if i = 1 then (if j = 0 then 0 else if j = 1 then a else c)
  else (if j = 0 then c else if j = 1 then -b else 0)

def raw (a b c : W) (T : Tensor (Port D H) W) : Matrix (Rows D H) (Rows D H) ℝ :=
  Matrix.of fun i j => cell (layer i) (layer j)
    (T a (address i) (address j)) (T b (address i) (address j)) (T c (address i) (address j))

/-- Inverse row operation on (x0,x1,y0,y1,z0,z1), fixed for a marked
swap, never chosen separately for different parts of the decomposition. -/
def fixRows (v : Rows D H → ℝ) : Rows D H → ℝ
  | .inl p => v (.inl p)
  | .inr (h,0) => v (.inr (h,5))
  | .inr (h,1) => v (.inr (h,1))
  | .inr (h,2) => v (.inr (h,1)) - v (.inr (h,4))
  | .inr (h,3) => v (.inr (h,3)) - v (.inr (h,0)) + v (.inr (h,5))
  | .inr (h,4) => v (.inr (h,0)) - v (.inr (h,5))
  | .inr (h,5) => v (.inr (h,2)) - v (.inr (h,1)) + v (.inr (h,4))

def liftM (a b c : W) (T : Tensor (Port D H) W) : Matrix (Rows D H) (Rows D H) ℝ :=
  Matrix.of fun i j => fixRows (fun k => raw a b c T k j) i

private theorem fix_add (u v : Rows D H → ℝ) (i : Rows D H) :
    fixRows (fun k => u k + v k) i = fixRows u i + fixRows v i := by
  rcases i with p|⟨h,k⟩
  · rfl
  fin_cases k <;> simp [fixRows] <;> ring

private theorem fix_scale (u : Rows D H → ℝ) (r : ℝ) (i : Rows D H) :
    fixRows (fun k => u k * r) i = fixRows u i * r := by
  rcases i with p|⟨h,k⟩
  · rfl
  fin_cases k <;> simp [fixRows] <;> ring

theorem raw_add (a b c : W) (T U : Tensor (Port D H) W) :
    raw a b c (T + U) = raw a b c T + raw a b c U := by
  ext i j
  simp only [raw, Matrix.of_apply, Pi.add_apply, Matrix.add_apply, cell]
  split_ifs <;> ring

def mapM (a b c : W) : Tensor (Port D H) W →+ Matrix (Rows D H) (Rows D H) ℝ where
  toFun := liftM a b c
  map_add' := by
    intro T U
    ext i j
    simp only [liftM,raw_add,Matrix.of_apply,Matrix.add_apply,fix_add]
  map_zero' := by
    have e : raw (D:=D) (H:=H) a b c 0 = 0 := by
      ext i j
      simp [raw,cell]
    ext i j
    rw [liftM, e, Matrix.of_apply]
    rcases i with p|⟨h,k⟩
    · rfl
    fin_cases k <;> simp [fixRows]

theorem mapM_apply (a b c : W) (T : Tensor (Port D H) W) :
    mapM a b c T = liftM a b c T := rfl

/-- Handles the pole a=0 separately. No bound on the scalar factors
is used, and no division enters the actual integer map. -/
private theorem two (a b c : ℝ) :
    ∃ u v s t : Fin 3 → ℝ, ∀ i j, cell i j a b c = u i * v j + s i * t j := by
  by_cases ha : a = 0
  · subst a
    refine ⟨fun i => if i = 0 then b else if i = 1 then c else 0,
      fun j => if j = 2 then 1 else 0, fun i => if i = 2 then 1 else 0,
      fun j => if j = 0 then c else if j = 1 then -b else 0, ?_⟩
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [cell]
  · refine ⟨fun i => if i = 0 then a else if i = 1 then 0 else c,
      fun j => if j = 0 then 1 else if j = 1 then 0 else b/a,
      fun i => if i = 0 then 0 else if i = 1 then a else -b,
      fun j => if j = 0 then 0 else if j = 1 then 1 else c/a, ?_⟩
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [cell,mul_div_cancel₀ _ ha]
    simp only [← mul_div_assoc]
    ring

private theorem homogeneous (i j : Fin 3) (a b c r : ℝ) :
    cell i j (r*a) (r*b) (r*c) = r * cell i j a b c := by
  unfold cell
  split_ifs <;> ring

theorem rank_pure [Fintype D] [Fintype H] (a b c : W)
    (x y : Port D H → ℝ) (z : W → ℝ) :
    (mapM a b c (pureT x y z)).rank ≤ 2 := by
  obtain ⟨u,v,s,t,eq⟩ := two (z a) (z b) (z c)
  let L (w : Fin 3 → ℝ) := fun i : Rows D H => x (address i) * w (layer i)
  let R (w : Fin 3 → ℝ) := fun i : Rows D H => y (address i) * w (layer i)
  have decomp (i j : Rows D H) :
      raw a b c (pureT x y z) i j = L u i * R v j + L s i * R t j := by
    simp only [raw,pureT,Matrix.of_apply,homogeneous,eq,L,R]
    ring
  have same : mapM a b c (pureT x y z) =
      Matrix.vecMulVec (fixRows (L u)) (R v) + Matrix.vecMulVec (fixRows (L s)) (R t) := by
    ext i j
    simp only [mapM_apply,liftM,Matrix.of_apply,decomp,fix_add,fix_scale,
      Matrix.add_apply,Matrix.vecMulVec_apply]
  rw [same]
  exact (Determinant.rank_add_le _ _).trans
    (Nat.add_le_add (Matrix.rank_vecMulVec_le _ _) (Matrix.rank_vecMulVec_le _ _))

theorem rank_lift [Fintype D] [Fintype H] (a b c : W) {T : Tensor (Port D H) W}
    {r : ℕ} (h : Width T r) : (mapM a b c T).rank ≤ 2*r := by
  classical
  obtain ⟨x,y,z,rfl⟩ := h
  rw [map_sum]
  exact (Determinant.rank_sum_le _ _).trans
    ((Finset.sum_le_sum (fun i _ => rank_pure a b c (x i) (y i) (z i))).trans
      (by simp [Nat.mul_comm]))

end
end VerifierLift
