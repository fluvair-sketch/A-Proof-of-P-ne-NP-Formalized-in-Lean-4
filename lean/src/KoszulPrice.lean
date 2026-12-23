import KoszulMap

/-!
Transport the two *combined* error terms. The height may vary by
piece. The two bills can have unrelated shapes but must use the same
replacement. Only the corrected lift is used for the determinant.
-/
namespace VerifierLift
noncomputable section
open PNP
variable {D H W I J : Type}

def Grid (s t v : ℝ) : Prop := ∃ z : ℤ, s * v = t * (z : ℝ)
def OnGrid (s t : ℝ) (T : Tensor I W) : Prop := ∀ w i j, Grid s t (T w i j)
def Tiny (ε : ℝ) (T : Tensor I W) : Prop := ∀ w i j, |T w i j| ≤ ε

theorem grid_zero (s t : ℝ) : Grid s t 0 := ⟨0,by simp⟩

theorem Grid.neg {s t u : ℝ} (h : Grid s t u) : Grid s t (-u) := by
  obtain ⟨x,hx⟩ := h
  exact ⟨-x,by rw [mul_neg,hx,Int.cast_neg,mul_neg]⟩

theorem Grid.add {s t u v : ℝ} (hu : Grid s t u) (hv : Grid s t v) :
    Grid s t (u+v) := by
  obtain ⟨x,hx⟩ := hu
  obtain ⟨y,hy⟩ := hv
  exact ⟨x+y,by rw [mul_add,hx,hy,Int.cast_add,mul_add]⟩

theorem Grid.sub {s t u v : ℝ} (hu : Grid s t u) (hv : Grid s t v) :
    Grid s t (u-v) := by rw [sub_eq_add_neg]; exact hu.add hv.neg

private theorem fixed_grid {s t : ℝ} (v : Rows D H → ℝ) (h : ∀ i, Grid s t (v i))
    (i : Rows D H) : Grid s t (fixRows v i) := by
  rcases i with p|⟨x,k⟩
  · exact h _
  fin_cases k <;> simp [fixRows] <;>
    first | exact h _ | exact (h _).sub (h _) | exact ((h _).sub (h _)).add (h _)

theorem lift_grid (a b c : W) {s t : ℝ} {T : Tensor (Port D H) W}
    (h : OnGrid s t T) (i j : Rows D H) : Grid s t (mapM a b c T i j) := by
  apply fixed_grid (fun k => raw a b c T k j)
  intro k
  simp only [raw,Matrix.of_apply,cell]
  split_ifs <;> first | exact h _ _ _ | exact grid_zero s t | exact (h _ _ _).neg

private theorem fixed_tiny {ε : ℝ} (hp : 0 ≤ ε)
    (v : Rows D H → ℝ) (h : ∀ i, |v i| ≤ ε)
    (i : Rows D H) : |fixRows v i| ≤ 3 * ε := by
  have one (k) : |v k| ≤ 3 * ε := by linarith only [h k,hp]
  have two (k m) : |v k - v m| ≤ ε + ε :=
    (abs_sub _ _).trans (add_le_add (h k) (h m))
  have three (k m n) : |v k - v m + v n| ≤ 3*ε :=
    (abs_add_le _ _).trans ((add_le_add (two k m) (h n)).trans (by linarith))
  rcases i with p|⟨x,k⟩
  · exact one _
  fin_cases k <;> simp [fixRows] <;>
    first | exact one _ | exact three _ _ _ | exact (two _ _).trans (by linarith only [hp])

theorem lift_tiny (a b c : W) {ε : ℝ} (hp : 0 ≤ ε)
    {T : Tensor (Port D H) W} (h : Tiny ε T) (i j : Rows D H) :
    |mapM a b c T i j| ≤ 3 * ε := by
  apply fixed_tiny hp (fun k => raw a b c T k j)
  intro k
  simp only [raw,Matrix.of_apply,cell]
  split_ifs <;> first | exact h _ _ _ | simpa only [abs_zero] using hp |
    rw [abs_neg]; exact h _ _ _

/-- A linear test into a square matrix. An integral linear map of row
norm at most delta transports both grids and the total error. -/
structure Test (I W J : Type) [Fintype J] where
  read : Tensor I W →+ Matrix J J ℝ
  scale : ℕ
  delta : ℝ
  cap : ∀ {T r}, Width T r → (read T).rank ≤ scale * r
  grid : ∀ {s t T}, OnGrid s t T → ∀ i j, Grid s t (read T i j)
  tiny : ∀ {ε T}, 0 ≤ ε → Tiny ε T → ∀ i j, |read T i j| ≤ delta * ε

def koszul [Fintype D] [Fintype H] (a b c : W) :
    Test (Port D H) W (Rows D H) :=
  ⟨mapM a b c,2,3,rank_lift a b c,lift_grid a b c,fun hp h => lift_tiny a b c hp h⟩

def single [Fintype I] (a : W) : Test I W I where
  read := { toFun := fun T => T a, map_zero' := rfl, map_add' := fun _ _ => rfl }
  scale := 1
  delta := 1
  grid := fun h i j => h a i j
  tiny := fun _ h i j => by rw [one_mul]; exact h a i j
  cap := by
    rintro _ r ⟨x,y,z,rfl⟩
    change ((∑ i, pureT (x i) (y i) (z i) : Tensor I W) a).rank ≤ 1 * r
    rw [Finset.sum_apply]
    have one (i : Fin r) : (pureT (x i) (y i) (z i) a).rank ≤ 1 := by
      have h : pureT (x i) (y i) (z i) a =
          Matrix.vecMulVec (x i) (fun j => y i j * z i a) := by
        ext j k
        simp [pureT,Matrix.vecMulVec_apply,mul_assoc]
      rw [h]
      exact Matrix.rank_vecMulVec_le _ _
    exact (Determinant.rank_sum_le _ _).trans
      ((Finset.sum_le_sum (fun i _ => one i)).trans (by simp))

/-- A whole piece may have width greater than one. Only its resulting
entries need to be cleared by its dyadic exponent. -/
structure Piece (I W : Type) where
  val : Tensor I W
  width : ℕ
  height : ℕ
  factors : Width val width
  clear : OnGrid (2^height) 1 val

structure Bill {I W : Type} (T : Tensor I W) where
  count : ℕ
  parts : Fin count → Piece I W
  G : Tensor I W
  L : Tensor I W
  eq : T = (∑ i, (parts i).val) + G + L

def Bill.price {T : Tensor I W} (b : Bill T) (q : ℕ) :=
  ∑ i, (q + (b.parts i).height) * (b.parts i).width

structure Joint {I W : Type} (T : Tensor I W) where
  F : Tensor I W
  Z : Tensor I W
  first : Bill (T + F - Z)
  second : Bill (Z - F)

def Joint.cost {T : Tensor I W} (u : Joint T) (q : ℕ) :=
  u.first.price q + u.second.price q

def Joint.precise {T : Tensor I W} (u : Joint T) (q : ℕ) : Prop :=
  OnGrid 1 (2^q) (u.first.G + u.second.G) ∧
  Tiny (1 / 2^q) (u.first.L + u.second.L)

variable [Fintype J] [DecidableEq J] {T : Tensor I W} {q : ℕ}

theorem Test.lower (p : Test I W J) (hT : p.read T = 1)
    (hw : (Fintype.card J : ℝ)^2 * (p.delta * (1 / 2^q)) ≤ 1/4)
    (u : Joint T) (hu : u.precise q) :
    q * Fintype.card J ≤ p.scale * u.cost q := by
  let both : (Fin u.first.count ⊕ Fin u.second.count) → Piece I W :=
    Sum.elim u.first.parts u.second.parts
  let C := fun i => p.read (both i).val
  let b := fun i => (both i).height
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
    rw [hT,map_add,map_add,map_sum] at eq
    exact eq
  have clear (i) : Determinant.Dyadic (b i) (C i) := by
    intro j k
    obtain ⟨z,hz⟩ := p.grid (both i).clear j k
    rw [one_mul] at hz
    exact ⟨z,hz⟩
  have lattice : Determinant.Divisible q (p.read G) := by
    intro i j
    obtain ⟨z,hz⟩ := p.grid hu.1 i j
    rw [one_mul] at hz
    exact ⟨z,hz⟩
  have win := Analytic.det_window (p.read L) (p.tiny (by positivity) hu.2) hw
  have lo := WeightedDet.bound q b C _ _ clear lattice all win.1 win.2
  refine lo.trans ?_
  calc
    _ ≤ ∑ i, p.scale * ((q + (both i).height) * (both i).width) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [mul_left_comm]
      exact Nat.mul_le_mul_left _ (p.cap (both i).factors)
    _ = p.scale * u.cost q := by
      rw [← Finset.mul_sum,Fintype.sum_sum_type]
      rfl

end
end VerifierLift
