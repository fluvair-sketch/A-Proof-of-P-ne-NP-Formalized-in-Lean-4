import WeavingColumn

/-!
# Every intermediate width can attain the same original charge

We split off the first t diagonal coordinates and compress the remaining
block geometrically. We do not use the existence of a qualified algorithm.
-/
namespace WeavingPaper.Spectrum
open PNP PNP.Determinant PNP.Replay
noncomputable section
variable {E t q : ℕ}

def crop (t : ℕ) (B : Square E) : Square E :=
  Matrix.of fun i j => if t ≤ i.val ∧ t ≤ j.val then B i j else 0

def diag (t E : ℕ) : Square E :=
  Matrix.of fun i j => if i.val < t ∧ i=j then 1 else 0

def cutL (q E t : ℕ) : Matrix (Slot E) (Fin 1) ℝ :=
  Matrix.of fun i _ => if t ≤ i.val then (2:ℝ)^(q*i.val) else 0

def cutR (q E t : ℕ) : Matrix (Fin 1) (Slot E) ℝ :=
  Matrix.of fun _ j => if t ≤ j.val then 1/(2:ℝ)^(q*j.val) else 0

theorem cut (q E t : ℕ) :
    cutL q E t * cutR q E t = crop t (Column.line q E).matrix := by
  ext i j
  have val : (Column.line q E).matrix i j = Column.entry q i j := Column.factor q i j
  by_cases a : t ≤ i.val <;> by_cases b : t ≤ j.val <;>
    simp [cutL,cutR,crop,Matrix.mul_apply,a,b,val,Column.entry,div_eq_mul_inv]

def tail (q E t : ℕ) : Piece E where
  width := 1
  height := q * (2^E-1-t)
  left := cutL q E t
  right := cutR q E t
  clears := by
    intro i j
    rw [cut,crop,Matrix.of_apply]
    split
    next h =>
      rw [show (Column.line q E).matrix i j = Column.entry q i j from Column.factor q i j,
        Column.entry,←mul_div_assoc,←pow_add]
      have bound : j.val ≤ 2^E-1-t+i.val := by omega
      have hi := Nat.mul_le_mul_left q bound
      rw [mul_add] at hi
      refine ⟨(2:ℤ)^(q*(2^E-1-t)+q*i.val-q*j.val),?_⟩
      rw [div_eq_iff (by positivity),Int.cast_pow,Int.cast_ofNat,←pow_add,
        Nat.sub_add_cancel hi]
    exact ⟨0,by simp⟩

def rows (E t : ℕ) : Matrix (Slot E) (Fin t) ℝ :=
  Matrix.of fun i k => if i.val=k.val then 1 else 0

theorem top_factor (E t : ℕ) : rows E t * (rows E t).transpose = diag t E := by
  ext i j
  rw [Matrix.mul_apply,diag,Matrix.of_apply]
  by_cases h : i.val<t
  · let l : Fin t := ⟨i.val,h⟩
    rw [Finset.sum_eq_single_of_mem l (Finset.mem_univ _)]
    · simp [l,rows,h,Fin.ext_iff,eq_comm]
    intro k _ ne
    have p : i.val ≠ k.val := fun e => ne (Fin.ext e.symm)
    simp [rows,p]
  have diff (k : Fin t) : i.val ≠ k.val := fun e => h (e.symm ▸ k.isLt)
  simp [rows,h,diff]

def top (E t : ℕ) : Piece E where
  width := t
  height := 0
  left := rows E t
  right := (rows E t).transpose
  clears := by
    intro i j
    rw [top_factor,diag,Matrix.of_apply]
    split
    · exact ⟨1,by simp⟩
    exact ⟨0,by simp⟩

theorem split (q E t : ℕ) :
    (1 : Square E) = (tail q E t).matrix + (top E t).matrix +
      crop t (Column.high q E) + crop t (Column.low q E) := by
  have a : (tail q E t).matrix = crop t (Column.line q E).matrix := cut q E t
  have b : (top E t).matrix = diag t E := top_factor E t
  rw [a,b]
  ext i j
  by_cases same : i=j
  · subst j
    by_cases h : t ≤ i.val
    · have z := congrArg (fun A : Square E => A i i) (Column.identity q E)
      simpa [crop,diag,h,not_lt.mpr h] using z
    simp [crop,diag,h,lt_of_not_ge h]
  by_cases good : t ≤ i.val ∧ t ≤ j.val
  · have z := congrArg (fun A : Square E => A i j) (Column.identity q E)
    simpa [crop,diag,same,good] using z
  simp [crop,diag,same,good]

theorem coarse (q E t : ℕ) : Divisible q (crop t (Column.high q E)) := by
  intro i j
  rw [crop,Matrix.of_apply]
  split
  · exact Column.lattice q E i j
  exact ⟨0,by simp⟩

theorem fine (q t : ℕ) (i j : Slot E) :
    |crop t (Column.low q E) i j| ≤ 1/(2:ℝ)^q := by
  rw [crop,Matrix.of_apply]
  split
  · exact Column.small q i j
  rw [abs_zero]; positivity

theorem exact_top (q E : ℕ) : crop (2^E-1) (Column.low q E) = 0 := by
  ext i j
  by_cases r : 2^E-1 ≤ i.val ∧ 2^E-1 ≤ j.val
  · have h : ¬ i < j := by
      change ¬ i.val < j.val
      have a : j.val < 2^E := j.isLt
      have b := r.1
      omega
    simp [crop,Column.low,h]
  rw [crop,Matrix.of_apply,ite_eq_right r,Matrix.zero_apply]

end
end WeavingPaper.Spectrum
