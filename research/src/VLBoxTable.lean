import VLBoxInverse

/-!
A Boolean relation on cube corners is stored in the differences of
two grid points.  One active row tries all possible witnesses through
translated columns. Any nonzero corner can orient all axes at once.
-/
namespace VerifierLift.Lattice
noncomputable section
open scoped Classical
open VerifierLift.Orbit (Sq Thin)
variable {n k : ℕ}

abbrev Cube (n : ℕ) := Fin n → Bool
abbrev Small (n k : ℕ) := Fin n → Fin k
abbrev Big (n k : ℕ) := Fin n → Fin (k+1)

def place (t : Small n k) : Big n k := fun i => (t i).castSucc
def shift (t : Small n k) (w : Cube n) : Big n k :=
  fun i => ⟨(t i).val + (if w i then 1 else 0),by have := (t i).isLt;split <;> omega⟩
def decode (t : Small n k) (u : Big n k) : Cube n :=
  fun i => decide ((t i).val < (u i).val)

theorem placed : Function.Injective (@place n k) := by
  intro s t eq;funext i
  have v := congrArg Fin.val (congrFun eq i)
  exact Fin.ext v

theorem shifted (w : Cube n) : Function.Injective (fun t : Small n k => shift t w) := by
  intro s t h;funext i
  have e := congrArg Fin.val (congrFun h i)
  simp only [shift] at e
  exact Fin.ext (Nat.add_right_cancel e)

theorem read_back (t : Small n k) (w : Cube n) : decode t (shift t w)=w := by
  funext i
  cases e : w i <;> simp [decode,shift,e]

def hit (V : Cube n → Prop) (t : Small n k) (u : Big n k) :=
  shift t (decode t u)=u ∧ V (decode t u)

theorem at_column (V : Cube n → Prop) (t : Small n k) (w : Cube n) :
    hit V t (shift t w) ↔ V w := by simp [hit,read_back]

def table (V : Cube n → Prop) (A : Finset (Small n k)) : Sq (Big n k) :=
  Matrix.of fun z u => if ∃ t ∈ A, place t=z ∧ hit V t u then 1 else 0

theorem at_row (V : Cube n → Prop) (A : Finset (Small n k)) (t : Small n k) (u : Big n k) :
    table V A (place t) u = if t∈A ∧ hit V t u then 1 else 0 := by
  simp [table,placed.eq_iff]

theorem at_shift (V : Cube n → Prop) (A : Finset (Small n k)) (t : Small n k) (w : Cube n) :
    table V A (place t) (shift t w) = if t∈A ∧ V w then 1 else 0 := by
  simp [at_row,at_column]

theorem thin (V : Cube n → Prop) (A : Finset (Small n k)) (i j : Big n k) :
    Thin (table V A i j) := by rw [table,Matrix.of_apply];split <;> simp [Thin]

theorem no_case {V : Cube n → Prop} (none : ¬∃ w, V w) (A : Finset (Small n k)) :
    table V A=0 := by
  ext i j
  have no : ¬∃ t ∈ A, place t=i ∧ hit V t j := by
    rintro ⟨t,_,_,h⟩
    exact none ⟨_,h.2⟩
  simp [table,no]

theorem outer (V : Cube n → Prop) (A : Finset (Small n k)) :
    (table V A).rank ≤ A.card := by
  refine (Matrix.rank_le_card_of_support_subset _ (A.image place) ?_).trans
    Finset.card_image_le
  rw [Function.support_subset_iff']
  intro i outside
  funext j
  have no : ¬∃ t ∈ A, place t=i ∧ hit V t j := by
    rintro ⟨t,h,eq,_⟩
    exact outside (Finset.mem_image.mpr ⟨t,h,eq⟩)
  change table V A i j=0
  simp [table,no]

def coordinate (w : Cube n) (t : Small n k) (i : Fin n) :=
  if w i then k-(t i).val else (t i).val

def height (w : Cube n) (t : Small n k) := ∑ i, coordinate w t i

theorem limit (w : Cube n) (t : Small n k) : height w t ≤ n*k := by
  have le (i) : coordinate w t i ≤ k := by
    rw [coordinate]
    split
    · exact Nat.sub_le _ _
    · exact (t i).isLt.le
  exact (Finset.sum_le_sum (fun i _ => le i)).trans_eq (by simp)

theorem advance {s t : Small n k} {v w : Cube n}
    (step : shift s v=shift t w) (diff : s≠t) : height w s < height w t := by
  have point (i : Fin n) :
      coordinate w s i ≤ coordinate w t i ∧ (s i ≠ t i → coordinate w s i < coordinate w t i) := by
    have e := congrArg Fin.val (congrFun step i)
    have u := (s i).isLt
    have z := (t i).isLt
    cases hw : w i <;> cases hv : v i <;>
      simp only [shift,coordinate,hw,hv,Bool.false_eq_true,ite_false,ite_true] at e ⊢ <;> omega
  obtain ⟨i,ne⟩ := Function.ne_iff.mp diff
  exact Finset.sum_lt_sum (fun j _ => (point j).1) ⟨i,Finset.mem_univ _,(point i).2 ne⟩

def core (V : Cube n → Prop) (A : Finset (Small n k)) (w : Cube n) : Sq (↥A) :=
  (table V A).submatrix (fun i : ↥A => place i.val) (fun j : ↥A => shift j.val w)

theorem progress {V : Cube n → Prop} (A : Finset (Small n k)) {w : Cube n} (hw : V w)
    (i j : ↥A) (nz : (1-core V A w) i j ≠ 0) : height w i.val < height w j.val := by
  by_cases eq : i=j
  · subst j
    simp [core,at_shift,hw,i.property] at nz
  have h : hit V i.val (shift j.val w) := by
    by_contra no
    simp [core,eq,at_row,no] at nz
  exact advance h.1 (fun e => eq (Subtype.ext e))

theorem small (V : Cube n → Prop) (A : Finset (Small n k)) (w : Cube n) (i j : ↥A) :
    Thin ((1-core V A w) i j) := by
  simp only [Matrix.sub_apply,Matrix.one_apply,core,Matrix.submatrix_apply,table,Matrix.of_apply]
  split_ifs <;> norm_num [Thin]

def bound (n k : ℕ) := ((k+1)^n+1)^(n*k)

theorem inverse {V : Cube n → Prop} (A : Finset (Small n k)) {w : Cube n} (hw : V w) :
    ∃ R : Sq (↥A), core V A w*R=1 ∧ ∀ i j, Coeff (bound n k) (R i j) := by
  let P := 1-core V A w
  have e := finite_inverse P (fun i : ↥A => height w i.val) (progress A hw)
    (fun i => limit _ _)
  have cap : Fintype.card (↥A) ≤ (k+1)^n := by
    rw [Fintype.card_coe]
    refine (Finset.card_le_univ _).trans ?_
    simp only [Small,Fintype.card_fun,Fintype.card_fin]
    exact Nat.pow_le_pow_left (Nat.le_succ _) _
  unfold P at e
  rw [sub_sub_cancel] at e
  exact ⟨_,e,ladder_cost _ (small V A w) cap _⟩

end
end VerifierLift.Lattice
