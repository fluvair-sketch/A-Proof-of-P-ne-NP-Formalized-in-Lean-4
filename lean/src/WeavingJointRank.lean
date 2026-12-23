import WeavingCore

/-!
# Aggregate paid rank across the two bills
The private, entrywise expansion below follows WeavingLattice through
mixed_scaled. The outer mask is chosen *before* the pieces are expanded.
This retains the rank of the paid sum even at different dyadic heights.
-/
namespace WeavingPaper.JointRank
open PNP PNP.Determinant PNP.Replay PNP.ArithmeticTransfer
noncomputable section
variable {ι α : Type} [Fintype ι] [DecidableEq ι]
private def source (C : α → Matrix ι ι ℝ) (G : Matrix ι ι ℝ) : Option α → Matrix ι ι ℝ
  | none => G
  | some i => C i

private def mixed (C : α → Matrix ι ι ℝ) (G : Matrix ι ι ℝ) (f : ι → Option α) :
    Matrix ι ι ℝ :=
  Matrix.of fun r j => source C G (f r) r j

private def weight (q : ℕ) (b : α → ℕ) : Option α → ℕ
  | none => 0
  | some i => q + b i

/-- Transpose the Leibniz formula so that the product index is the row. -/
private theorem det_by_rows (M : Matrix ι ι ℝ) :
    M.det = ∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ r, M r (σ r) := by
  simpa only [Matrix.det_transpose, Matrix.transpose_apply] using Matrix.det_apply' M.transpose

private theorem det_eq_sum_mixed [Fintype α] (C : α → Matrix ι ι ℝ) (G : Matrix ι ι ℝ) :
    ((∑ i, C i) + G).det = ∑ f : ι → Option α, (mixed C G f).det := by
  have hsum : (∑ i, C i) + G = ∑ a, source C G a := by
    rw [Fintype.sum_option]
    exact add_comm _ _
  rw [hsum]
  simp only [det_by_rows, mixed, Matrix.of_apply, Matrix.sum_apply]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Fintype.prod_sum (κ := fun _ : ι => Option α) (fun r a => source C G a r (σ r)),
    Finset.mul_sum]

/-- Count each fiber of the row selection using the rank of its own source. -/
private theorem weight_le [Fintype α] (q : ℕ) (b : α → ℕ)
    (C : α → Matrix ι ι ℝ) (G : Matrix ι ι ℝ) (f : ι → Option α)
    (hne : (mixed C G f).det ≠ 0) :
    (∑ r, weight q b (f r)) ≤ ∑ i, (q + b i) * (C i).rank := by
  classical
  rw [← Finset.sum_fiberwise' Finset.univ f (weight q b), Fintype.sum_option]
  simp only [weight, Finset.sum_const_zero, zero_add]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  refine Nat.mul_le_mul_left _ ?_
  refine PNP.Determinant.card_le_rank_of_rows_eq (C i) (mixed C G f) _ ?_ hne
  intro r hr j
  simp only [mixed, Matrix.of_apply, (Finset.mem_filter.mp hr).2, source]

/-- Clearing the denominators row by row leaves a factor of `2^q` in every row.
The remaining integer is the determinant of the resulting integer matrix. -/
private theorem mixed_scaled (q : ℕ) (b : α → ℕ) (C : α → Matrix ι ι ℝ)
    (G : Matrix ι ι ℝ) (f : ι → Option α)
    (hC : ∀ i, PNP.Determinant.Dyadic (b i) (C i))
    (hG : PNP.Determinant.Divisible q G) :
    ∃ z : ℤ, (2 : ℝ) ^ (∑ r, weight q b (f r)) * (mixed C G f).det =
      (2 : ℝ) ^ (q * Fintype.card ι) * (z : ℝ) := by
  have hentry : ∀ r j, ∃ z : ℤ, (2 : ℝ) ^ weight q b (f r) * mixed C G f r j =
      (2 : ℝ) ^ q * (z : ℝ) := by
    intro r j
    cases hr : f r with
    | none =>
      simpa only [weight, pow_zero, one_mul, mixed, Matrix.of_apply, hr, source] using hG r j
    | some i =>
      obtain ⟨z, hz⟩ := hC i r j
      refine ⟨z, ?_⟩
      simp only [weight, pow_add, mul_assoc, mixed, Matrix.of_apply, hr, source, hz]
  choose z hz using hentry
  let Z : Matrix ι ι ℤ := Matrix.of z
  have hmat : Matrix.of (fun r j => (2 : ℝ) ^ weight q b (f r) * mixed C G f r j) =
      (2 : ℝ) ^ q • Z.map (fun x => (x : ℝ)) := by
    ext r j
    rw [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply]
    exact hz r j
  refine ⟨Z.det, ?_⟩
  rw [← Finset.prod_pow_eq_pow_sum, ← Matrix.det_mul_column, hmat, Matrix.det_smul,
    pow_mul, Int.cast_det]


variable [Fintype α]


private theorem grouped (q : ℕ) (b : α → ℕ) (C : α → Matrix ι ι ℝ)
    (G : Matrix ι ι ℝ) (hC : ∀ i, Dyadic (b i) (C i)) (hG : Divisible q G)
    (low : q * (∑ i, C i).rank + (∑ i, b i * (C i).rank) < q * Fintype.card ι)
    (s : Finset ι) :
    ∃ z : ℤ, (PNP.Determinant.mixed (∑ i, C i) G s).det = 2 * (z : ℝ) := by
  classical
  by_cases cut : (∑ i, C i).rank < s.card
  · exact ⟨0, by simp [mixed_det_eq_zero_of_rank_lt _ _ _ cut]⟩
  let P := Matrix.diagonal (fun r : ι => if r ∈ s then (1:ℝ) else 0)
  let D := fun i => P * C i
  let H := Matrix.of fun r j => if r ∈ s then 0 else G r j
  have dr (i : α) (r j : ι) : D i r j = if r ∈ s then C i r j else 0 := by
    simp [D, P, Matrix.diagonal_mul, ite_mul]
  have dy : ∀ i, Dyadic (b i) (D i) := by
    intro i r j
    rw [dr]
    split
    · exact hC i r j
    exact ⟨0, by simp⟩
  have grid : Divisible q H := by
    intro r j
    by_cases hr : r ∈ s
    · exact ⟨0, by simp [H, hr]⟩
    simpa [H,hr] using hG r j
  have eq : PNP.Determinant.mixed (∑ i, C i) G s = (∑ i, D i) + H := by
    ext r j
    by_cases hr : r ∈ s <;> simp [mixed_apply,Matrix.sum_apply,dr,H,hr]
  have parity (f : ι → Option α) : ∃ z : ℤ, (mixed D H f).det = 2 * (z : ℝ) := by
    by_cases nz : (mixed D H f).det = 0
    · exact ⟨0, by simp [nz]⟩
    have row (r : ι) :
        weight q b (f r) ≤ (if r ∈ s then q else 0) + weight 0 b (f r) := by
      cases hr : f r with
      | none => simp [weight]
      | some i =>
        by_cases rs : r ∈ s
        · simp [weight,rs]
        exact (nz (Matrix.det_eq_zero_of_row_eq_zero r (by
          intro j
          simp [mixed,hr,source,dr,rs]))).elim
    have mask : (∑ r : ι, if r ∈ s then q else 0) = q * s.card := by
      rw [← Finset.sum_filter, show Finset.univ.filter (fun r => r ∈ s) = s by ext; simp]
      simp [Nat.mul_comm]
    have h0 := weight_le 0 b D H f nz
    simp only [zero_add] at h0
    have hb : (∑ r, weight 0 b (f r)) ≤ ∑ i, b i * (C i).rank :=
      h0.trans (Finset.sum_le_sum fun i _ =>
        Nat.mul_le_mul_left _ (Matrix.rank_mul_le_right P (C i)))
    have he : (∑ r, weight q b (f r)) + 1 ≤ q * Fintype.card ι := by
      apply Nat.succ_le_of_lt
      refine lt_of_le_of_lt ?_ low
      refine (Finset.sum_le_sum (s:=Finset.univ) (fun r _ => row r)).trans ?_
      rw [Finset.sum_add_distrib,mask]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ (le_of_not_gt cut)) hb
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le he
    obtain ⟨z, hz⟩ := mixed_scaled q b D H f dy grid
    refine ⟨(2:ℤ)^t*z,?_⟩
    apply mul_left_cancel₀ (show (2:ℝ)^(∑ r, weight q b (f r)) ≠ 0 by positivity)
    rw [hz, ht, pow_add, pow_add, pow_one, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
    ring
  choose z hz using parity
  refine ⟨∑ f, z f, ?_⟩
  rw [eq,det_eq_sum_mixed,Int.cast_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun f _ => hz f

/-- Only the rank of the paid *sum* is needed in the base charge. -/
theorem collective (q : ℕ) (b : α → ℕ) (C : α → Matrix ι ι ℝ)
    (G : Matrix ι ι ℝ) (hC : ∀ i, Dyadic (b i) (C i)) (hG : Divisible q G)
    (pos : 0 < |((∑ i, C i) + G).det|) (small : |((∑ i, C i) + G).det| < 2) :
    q * Fintype.card ι ≤ q * (∑ i, C i).rank + ∑ i, b i * (C i).rank := by
  by_contra! low
  choose z hz using grouped q b C G hC hG low
  have even : ((∑ i, C i) + G).det = 2 * ((∑ s, z s : ℤ) : ℝ) := by
    rw [det_add_eq_sum_mixed,Int.cast_sum,Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => hz s
  rw [even, abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at pos small
  have lower : (0:ℝ) < |((∑ s, z s : ℤ) : ℝ)| := by linarith
  have upper : |((∑ s, z s : ℤ) : ℝ)| < (1:ℝ) := by linarith
  have l : (0:ℤ) < |∑ s, z s| := by exact_mod_cast lower
  have h : |∑ s, z s| < (1:ℤ) := by exact_mod_cast upper
  omega

variable {E n q : ℕ}

def paid {A : Square E} (B : Bill (E:=E) A) : Square E :=
  ∑ i, (B.parts i).matrix

theorem paid_le {A : Square E} (B : Bill (E:=E) A) :
    (paid B).rank ≤ width B :=
  (rank_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (B.parts i).rank_cap)

/-- Each redundant paid direction costs at least q beyond the optimum. -/
theorem surcharge (u : Book E) (hE : 1 ≤ E) (hq : 4*E ≤ q)
    (good : Accurate u q) :
    q * 2^E + q * (width u.first + width u.second) ≤
      u.total q + q * (paid u.first + paid u.second).rank := by
  let p : (Fin u.first.count ⊕ Fin u.second.count) → Piece E :=
    Sum.elim u.first.parts u.second.parts
  let C := fun i => (p i).matrix
  let b := fun i => (p i).height
  have sums : (∑ i, C i) = paid u.first + paid u.second := by
    rw [Fintype.sum_sum_type]
    rfl
  have eq : (1 : Square E) - (u.first.L + u.second.L) =
      (∑ i, C i) + (u.first.G + u.second.G) := by
    rw [sums,sub_eq_iff_eq_add]
    refine (diagonal u.run).symm.trans ?_
    refine (congrArg₂ (· + ·) u.first.identity u.second.identity).trans ?_
    unfold paid
    ac_rfl
  obtain ⟨pos,small⟩ := Analytic.det_window _ good.2 (window hE hq)
  rw [eq] at pos small
  have h := collective q b C _ (fun i => (p i).clears) good.1 pos small
  have fee : (∑ i, b i * (C i).rank) ≤ overhead u.first + overhead u.second := by
    refine (Finset.sum_le_sum (s:=Finset.univ)
      (fun i _ => Nat.mul_le_mul_left (b i) (p i).rank_cap)).trans ?_
    rw [Fintype.sum_sum_type]
    exact le_rfl
  rw [sums,Fintype.card_fin] at h
  rw [Book.total,price_split,price_split,Nat.mul_add]
  omega

theorem joint_rank (s : Weaving.Supply) (v : Joint s n) (pos : 0<n)
    (hq : 4*(3*n) ≤ q) (ok : v.precise q)
    (price : v.charge q < q*2^(3*n)+q) :
    (paid v.first + paid v.second).rank = width v.first + width v.second ∧
    (paid v.first).rank = width v.first ∧ (paid v.second).rank = width v.second := by
  have h : q*2^(3*n) + q*(width v.first + width v.second) ≤
      v.charge q + q * (paid v.first + paid v.second).rank :=
    surcharge v.toBook (by omega) hq ok
  have a := paid_le v.first
  have b := paid_le v.second
  have c := rank_add_le (paid v.first) (paid v.second)
  have d : width v.first + width v.second ≤ (paid v.first + paid v.second).rank := by
    by_contra! bad
    have e := Nat.mul_le_mul_left q bad
    rw [Nat.mul_succ] at e
    omega
  omega

end
end WeavingPaper.JointRank

#print axioms WeavingPaper.JointRank.collective
#print axioms WeavingPaper.JointRank.surcharge
#print axioms WeavingPaper.JointRank.joint_rank

namespace WeavingPaper.JointRank
open PNP PNP.Determinant PNP.Replay PNP.ArithmeticTransfer
noncomputable section
variable {E n q : ℕ}
private def blank (E d : ℕ) : Piece E where
  width := d
  height := 0
  left := 0
  right := 0
  clears := by intro i j; exact ⟨0,by simp⟩

private theorem blank_zero (E d : ℕ) : (blank E d).matrix = 0 := by
  change (0 : Matrix (Slot E) (Fin d) ℝ) * (0 : Matrix (Fin d) (Slot E) ℝ) = 0
  exact Matrix.zero_mul _

private theorem extra {X : Type} [AddCommMonoid X] {m : ℕ} (w : Piece E)
    (u : Fin m → Piece E) (f : Piece E → X) :
    (∑ i : Fin (m+1), f (Fin.cases (motive:=fun _ => Piece E) w u i)) =
      f w + ∑ i, f (u i) := by
  rw [Fin.sum_univ_succ]
  simp [Fin.cases]

private def pad {A : Square E} (B : Bill (E:=E) A) (d : ℕ) :
    Bill (E:=E) A where
  count := B.count+1
  parts := Fin.cases (motive:=fun _ => Piece E) (blank E d) B.parts
  G := B.G
  L := B.L
  identity := by
    rw [extra (blank E d) B.parts Piece.matrix,blank_zero,zero_add]
    exact B.identity

private theorem pad_rules {A : Square E} (B : Bill (E:=E) A) (d q : ℕ) :
    paid (pad B d)=paid B ∧ width (pad B d)=d+width B ∧
    (pad B d).price q=q*d+B.price q := by
  have a := extra (blank E d) B.parts Piece.matrix
  rw [blank_zero,zero_add] at a
  have b := extra (blank E d) B.parts Piece.width
  have c := extra (blank E d) B.parts (fun x => (q+x.height)*x.width)
  rw [show (blank E d).height=0 from rfl,add_zero] at c
  exact ⟨a,b,c⟩

/-- Exact minimum for every prescribed rank and every surplus width.
    The history, source and original tolerance are all held fixed. -/
theorem joint_minimum (s : Weaving.Supply) (r : Run (3*n)) (pos : 0<n)
    (hq : 4*(3*n) ≤ q) {k : ℕ} (lo : 1 ≤ k) (hi : k ≤ 2^(3*n)) (d : ℕ) :
    IsLeast {p : ℕ | ∃ v : Joint s n, v.run=r ∧ v.precise q ∧
      (paid v.first+paid v.second).rank=k ∧ width v.first+width v.second=k+d ∧
      v.charge q=p} (q*2^(3*n)+q*d) := by
  constructor
  · obtain ⟨v,run,ok,_,price,ws⟩ :=
      (joint_spectrum s r pos hq 0 k).mpr ⟨lo,hi,Or.inl rfl⟩
    have full := (joint_rank s v pos hq ok (by omega)).1.trans ws
    let z : Joint s n := ⟨v.run,pad v.first d,v.second⟩
    obtain ⟨a,b,c⟩ := pad_rules v.first d q
    refine ⟨z,run,ok,?_,?_,?_⟩
    · change (paid (pad v.first d)+paid v.second).rank=k
      rwa [a]
    · change width (pad v.first d)+width v.second=k+d
      rw [b,add_assoc,ws,add_comm]
    · change (pad v.first d).price q+v.second.price q=_
      rw [c,add_assoc,← Joint.charge,price,add_comm]
  rintro _ ⟨v,_,ok,rk,ws,rfl⟩
  have h : q*2^(3*n) + q*(width v.first + width v.second) ≤
      v.charge q + q * (paid v.first + paid v.second).rank :=
    surcharge v.toBook (by omega) hq ok
  rw [rk,ws,Nat.mul_add] at h
  omega

/-- An unconditional sufficiency test on any alleged supplied joint bill.
    The overlap and price must be witnessed by the *same* bill. -/
theorem incompatible (s : Weaving.Supply) (v : Joint s n) (pos : 0<n)
    (hq : 4*(3*n) ≤ q) (ok : v.precise q)
    (overlap : (paid v.first + paid v.second).rank <
      (paid v.first).rank + (paid v.second).rank) :
    q * 2^(3*n) + q ≤ v.charge q := by
  by_contra! cheap
  obtain ⟨a,b,c⟩ := joint_rank s v pos hq ok cheap
  omega

end
end WeavingPaper.JointRank

#print axioms WeavingPaper.JointRank.joint_minimum
#print axioms WeavingPaper.JointRank.incompatible
