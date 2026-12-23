import PNP.Replay

/-! Exact positive slots and the three-input tensor. The gate H is
existential on the formula side. We take a difference only AFTER
existential projection. All arithmetic below is over the reals. -/
namespace DefectTensor
noncomputable section
open scoped Classical
abbrev Site := Fin 10 × Bool
abbrev Axis (n : ℕ) := Fin n → Bool
abbrev Mat (n : ℕ) := Matrix (Axis n) (Axis n) ℝ
variable {n : ℕ}

def occupied (H : Prop) (s : Bool) (p : Site) : Prop :=
  ∃ b : ℕ, (b = 0 ∨ b = 9) ∧ p.1.val ≤ b ∧
    (s = true → p.2 = true → p.1.val < b ∨ H)

def tags (H : Prop) (s : Bool) := Finset.univ.filter (occupied H s)
def tip : Site := (9,true)

theorem exactly (H : Prop) (s : Bool) (p : Site) :
    p ∈ tags H s ↔ (s = true → p = tip → H) := by
  rw [tags,Finset.mem_filter,and_iff_right (Finset.mem_univ _)]
  constructor
  · rintro ⟨b, hb, -, strict⟩ hs rfl
    rcases strict hs rfl with lt|e
    · change 9 < b at lt
      omega
    · exact e
  · intro h
    refine ⟨9,Or.inr rfl,by omega,fun hs ht => ?_⟩
    by_cases lt : p.1.val < 9
    · exact Or.inl lt
    · exact Or.inr (h hs (Prod.ext (Fin.ext (by change p.1.val = 9; omega)) ht))

theorem counts (H : Prop) :
    (tags H false).card = 20 ∧ (tags H true).card = if H then 20 else 19 := by
  have all : (Finset.univ : Finset Site).card = 20 := by
    simp [Site,Fintype.card_prod]
  have left : tags H false = Finset.univ := by ext p; simp [exactly]
  refine ⟨left ▸ all,?_⟩
  by_cases e : H
  · have h : tags H true = Finset.univ := by ext p; simp [exactly,e]
    rw [h,all,ite_eq_left e]
  · have h : tags H true = Finset.univ.erase tip := by ext p; simp [exactly,e]
    rw [h,Finset.card_erase_of_mem (Finset.mem_univ _),all,ite_eq_right e]

def hit (u v w : Axis n) : Prop := ∃ i, (u i && v i && w i) = true
def gap (H : Prop) : ℝ := ((tags H false).card : ℝ) - (tags H true).card
def T (P : Prop) (u v w : Axis n) : ℝ := gap (P ∨ hit u v w)

theorem gap_eq (H : Prop) : gap H = if H then 0 else 1 := by
  rw [gap,(counts H).1,(counts H).2]
  by_cases e : H <;> norm_num [e]

def bit (a b c : Bool) : ℝ := if (a && b && c) = true then 0 else 1

theorem local_product (P : Prop) (u v w : Axis n) :
    T P u v w = (if P then 0 else 1) * ∏ i, bit (u i) (v i) (w i) := by
  rw [T,gap_eq]
  by_cases p : P
  · simp [p]
  by_cases h : hit u v w
  · rw [ite_eq_left (Or.inr h)]
    obtain ⟨i,hi⟩ := h
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [bit,hi]),mul_zero]
  · have a (i : Fin n) : (u i && v i && w i) ≠ true := fun e => h ⟨i,e⟩
    simp [p,h,bit,a]

/-- A separated three-leg expansion. Each coefficient multiplies
three functions of independent arguments. -/
def entry (a b : Bool) : ℝ := if a = true ∧ b = false then 0 else 1
def sign (a : Bool) : ℝ := if a then -1 else 1
def leg (r u : Axis n) : ℝ := ∏ i, entry (r i) (u i)
def coeff (r : Axis n) : ℝ := ∏ i, sign (r i)

theorem expansion (P : Prop) (u v w : Axis n) :
    T P u v w = (if P then 0 else 1) *
      ∑ r : Axis n, coeff r * leg r u * leg r v * leg r w := by
  have local_eq (a b c : Bool) : bit a b c =
      ∑ t : Bool, sign t * entry t a * entry t b * entry t c := by
    cases a <;> cases b <;> cases c <;>
      norm_num [bit,sign,entry,Fintype.sum_bool]
  rw [local_product]
  simp_rw [local_eq]
  rw [Fintype.prod_sum (κ := fun _ : Fin n => Bool)
    (fun i t => sign t * entry t (u i) * entry t (v i) * entry t (w i))]
  simp only [Finset.prod_mul_distrib,coeff,leg]

def ones (n : ℕ) : Axis n := fun _ => true
def slice (P : Prop) (n : ℕ) : Mat n := Matrix.of fun u v => T P u v (ones n)

theorem when_open {P : Prop} (h : P) (n : ℕ) : slice P n = 0 := by
  ext u v
  simp [slice,local_product,h]

theorem axis_size (n : ℕ) : Fintype.card (Axis n) = 2^n := by
  simp [Axis]

/-- The integer inverse of [[1,1],[1,0]]. -/
def invBit (a b : Bool) : ℝ := if a then (if b then -1 else 1) else (if b then 1 else 0)
def undo (n : ℕ) : Mat n := Matrix.of fun u v => ∏ i, invBit (u i) (v i)

theorem bit_inverse (a b : Bool) :
    (∑ t : Bool, invBit a t * bit t b true) = if a = b then 1 else 0 := by
  cases a <;> cases b <;> norm_num [invBit,bit,Fintype.sum_bool]

theorem inverse {P : Prop} (h : ¬P) (n : ℕ) : undo n * slice P n = 1 := by
  ext u v
  simp only [Matrix.mul_apply,undo,slice,Matrix.of_apply,local_product,ite_eq_right h,
    one_mul,ones,← Finset.prod_mul_distrib,Matrix.one_apply]
  rw [← Fintype.prod_sum (κ := fun _ : Fin n => Bool)
    (fun i t => invBit (u i) t * bit t (v i) true)]
  simp_rw [bit_inverse]
  by_cases eq : u = v
  · subst v; simp
  · have diff : ∃ i, u i ≠ v i := by
      by_contra! same
      exact eq (funext same)
    obtain ⟨i,hi⟩ := diff
    rw [ite_eq_right eq]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

theorem rank_closed {P : Prop} (h : ¬P) (n : ℕ) :
    (slice P n).rank = 2^n := by
  have lo := Matrix.rank_mul_le_right (undo n) (slice P n)
  rw [inverse h,Matrix.rank_one,axis_size] at lo
  exact le_antisymm (by simpa only [axis_size] using Matrix.rank_le_card_width (slice P n)) lo

end
end DefectTensor
