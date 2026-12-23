import Multilinear
import Mathlib.Algebra.BigOperators.Fin

/-!
# One multilinear value recovers every existential bit of a fixed board

The Boolean addresses comprise a head of a bits and a witness of n bits.
In particular a=6 indexes all 64 cells of an 8 by 8 board. The sole-slot
and sole-witness promises are both unnecessary for this control. The field
size condition is essential to this encoding. All statements concern
queries to a multilinear extension, not evaluation from an ordinary input.
-/
namespace BarrierRoundTrip.ExtensionBound.CountRead
open MvPolynomial Finset
open scoped Classical
noncomputable section

abbrev Bits (m : ℕ) := Fin m → Bool
abbrev Matrix (a n : ℕ) := Bits a → Bits n → Bool
abbrev Wire (a n : ℕ) := Fin a ⊕ Fin n
variable {a n p : ℕ}

def index (c : Bits a) : ℕ := ∑ i : Fin a, if c i then 2^i.val else 0

private theorem step (c : Bits (a+1)) :
    index c = (if c 0 then 1 else 0) + 2 * index (fun i : Fin a => c i.succ) := by
  rw [index, Fin.sum_univ_succ, index, mul_sum]
  simp [pow_succ, Nat.mul_comm]

theorem index_lt (c : Bits a) : index c < 2^a := by
  induction a with
  | zero => simp [index]
  | succ a ih =>
    have t := ih (fun i : Fin a => c i.succ)
    rw [step,pow_succ]
    split <;> omega

theorem index_injective (a : ℕ) : Function.Injective (index (a:=a)) := by
  induction a with
  | zero => exact fun _ _ _ => Subsingleton.elim _ _
  | succ a ih =>
    intro c d h
    rw [step,step] at h
    have both : c 0 = d 0 ∧
        index (fun i : Fin a => c i.succ) = index (fun i : Fin a => d i.succ) := by
      cases ec : c 0 <;> cases ed : d 0 <;> simp [ec,ed] at h <;> constructor <;>
        first | rfl | omega
    exact funext (Fin.cases both.1 (fun i => congrFun (ih both.2) i))

private def digits (m : Bits a → ℕ) (k : ℕ) : ℕ :=
  ∑ c : Bits a, if index c = k then m c else 0

private theorem digit_at (m : Bits a → ℕ) (c : Bits a) : digits m (index c) = m c := by
  rw [digits, sum_eq_single c]
  · exact ite_eq_left rfl
  · exact fun u _ h => ite_eq_right (fun e => h (index_injective a e))
  · simp

private theorem digit_lt {b : ℕ} (hb : 0 < b) (m : Bits a → ℕ) (small : ∀ c, m c < b)
    (k : ℕ) : digits m k < b := by
  by_cases hit : ∃ c : Bits a, index c = k
  · obtain ⟨c,rfl⟩ := hit
    rw [digit_at]
    exact small _
  · have zero : digits m k = 0 :=
      sum_eq_zero fun c _ => ite_eq_right (fun e => hit ⟨c,e⟩)
    exact zero.trans_lt hb

private def partialSum (b : ℕ) (f : ℕ → ℕ) (d : ℕ) : ℕ :=
  ∑ k ∈ range d, f k * b^k

private theorem partial_lt (b : ℕ) (f : ℕ → ℕ) (small : ∀ i, f i < b) (d : ℕ) :
    partialSum b f d < b^d := by
  induction d with
  | zero => simp [partialSum]
  | succ d ih =>
    have e := Nat.mul_le_mul_right (b^d) (show f d + 1 ≤ b from small d)
    rw [Nat.add_mul,one_mul] at e
    rw [partialSum, sum_range_succ, pow_succ', ← partialSum]
    omega

private theorem partial_digit (b : ℕ) (hb : 0 < b) (f : ℕ → ℕ) (small : ∀ i, f i < b)
    (d k : ℕ) (lt : k < d) : partialSum b f d / b^k % b = f k := by
  induction d with
  | zero => omega
  | succ d ih =>
    rw [partialSum, sum_range_succ, ← partialSum]
    have pos : 0 < b^k := Nat.pow_pos hb
    by_cases top : d = k
    · subst d
      rw [Nat.add_mul_div_right _ _ pos, Nat.div_eq_of_lt (partial_lt _ _ small k),
        Nat.zero_add, Nat.mod_eq_of_lt (small k)]
    · have rest : k < d := by omega
      have eq : f d * b^d = (f d * b^(d-k-1)*b) * b^k := by
        rw [Nat.mul_assoc (f d) _ b, ← pow_succ, Nat.mul_assoc, ← pow_add]
        rw [show d-k-1+1+k=d by omega]
      rw [eq, Nat.add_mul_div_right _ _ pos, Nat.add_mul_mod_self_right, ih rest]

def packed (b : ℕ) (m : Bits a → ℕ) := ∑ c, m c * b^(index c)

private theorem packed_eq (b : ℕ) (m : Bits a → ℕ) :
    packed b m = partialSum b (digits m) (2^a) := by
  unfold partialSum digits
  simp_rw [Finset.sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro c _
  rw [sum_eq_single_of_mem (index c) (mem_range.mpr (index_lt c))]
  · rw [ite_eq_left rfl]
  · intro j _ ne
    rw [ite_eq_right (Ne.symm ne), zero_mul]

theorem packed_lt {b : ℕ} (hb : 0 < b) (m : Bits a → ℕ) (small : ∀ c, m c < b) :
    packed b m < b^(2^a) := by
  rw [packed_eq]
  exact partial_lt _ _ (digit_lt hb _ small) _

theorem unpack {b : ℕ} (hb : 0 < b) (m : Bits a → ℕ) (small : ∀ c, m c < b)
    (c : Bits a) : packed b m / b^(index c) % b = m c := by
  rw [packed_eq, partial_digit b hb _ (digit_lt hb m small) _ _ (index_lt c), digit_at]

def base (n : ℕ) := 2^n+1
def witnesses (T : Matrix a n) (c : Bits a) : Finset (Bits n) :=
  univ.filter fun w => T c w = true
def count (T : Matrix a n) (c : Bits a) := (witnesses T c).card

theorem count_lt (T : Matrix a n) (c : Bits a) : count T c < base n := by
  have h := Finset.card_le_univ (witnesses T c)
  rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] at h
  exact Nat.lt_succ_of_le h

variable [Fact (Nat.Prime p)]

def Represents (T : Matrix a n) (P : MvPolynomial (Wire a n) (ZMod p)) :=
  ∀ (c : Bits a) (w : Bits n),
    eval (vertex (Sum.elim c w)) P = if T c w then 1 else 0

def table (T : Matrix a n) : MvPolynomial (Wire a n) (ZMod p) :=
  ∑ c, ∑ w ∈ witnesses T c, indicator (Sum.elim c w)

theorem table_low (T : Matrix a n) (i : Wire a n) :
    degreeOf i (table T : MvPolynomial (Wire a n) (ZMod p)) ≤ 1 := by
  apply (degreeOf_sum_le _ _ _).trans
  apply Finset.sup_le
  intro c _
  apply (degreeOf_sum_le _ _ _).trans
  exact Finset.sup_le fun w _ => indicator_degree _ _

theorem table_represents (T : Matrix a n) : Represents (p:=p) T (table T) := by
  intro c w
  rw [table,map_sum,sum_eq_single c]
  · rw [map_sum,witnesses,sum_filter,sum_eq_single w]
    · simp [indicator_value]
    · intro j _ ne
      have diff : Sum.elim c w ≠ Sum.elim c j :=
        fun h => ne (funext fun i => congrFun h.symm (Sum.inr i))
      simp [indicator_value,diff]
    · simp
  · intro d _ ne
    rw [map_sum]
    apply sum_eq_zero
    intro j _
    have diff : Sum.elim c w ≠ Sum.elim d j :=
      fun h => ne (funext fun i => congrFun h.symm (Sum.inl i))
    simp [indicator_value,diff]
  · simp

def ratio (n p : ℕ) (j : ℕ) : ZMod p := (base n : ZMod p) ^ (2 ^ j)

def probe (a n p : ℕ) [Fact (Nat.Prime p)] : Wire a n → ZMod p :=
  Sum.elim (fun i : Fin a => ratio n p i.val / (1 + ratio n p i.val))
    (fun _ : Fin n => (1 : ZMod p) / 2)

def scale (a n p : ℕ) : ZMod p :=
  (∏ i : Fin a, (1 + ratio n p i.val)) * 2^n

private def weight (x : ZMod p) (b : Bool) := if b then x else 1 + (-1 : ZMod p) * x

private theorem field_weight (x : ZMod p) (nz : 1 + x ≠ 0) (b : Bool) :
    (1+x) * weight (x / (1+x)) b = if b then x else 1 := by
  cases b
  · change (1+x) * (1 + (-1 : ZMod p) * (x/(1+x))) = 1
    rw [neg_one_mul,← sub_eq_add_neg,mul_sub,mul_one,mul_div_cancel₀ x nz,add_sub_cancel_right]
  · exact mul_div_cancel₀ x nz

private theorem nz_of_lt {k : ℕ} (pos : 0 < k) (small : k < p) : (k : ZMod p) ≠ 0 := by
  intro zero
  have e := ZMod.val_natCast_of_lt small
  rw [zero,ZMod.val_zero] at e
  omega

private theorem ratio_ok (large : base n ^ (2^a) < p) (i : Fin a) : 1 + ratio n p i.val ≠ 0 := by
  have hb : 1 < base n := Nat.succ_lt_succ (Nat.pow_pos (by decide : 0 < 2))
  have small : base n ^ (2^i.val) < base n ^ (2^a) :=
    Nat.pow_lt_pow_right hb (Nat.pow_lt_pow_right (by decide) i.isLt)
  have h := nz_of_lt (show 0 < base n^(2^i.val)+1 by omega)
    (lt_of_le_of_lt (Nat.succ_le_of_lt small) large)
  simpa only [Nat.cast_add,Nat.cast_pow,Nat.cast_one,add_comm,ratio] using h

private theorem half (large : base n ^ (2^a) < p) (b : Bool) :
    (2 : ZMod p) * weight (1/2) b = 1 := by
  have hb : 1 < base n := Nat.succ_lt_succ (Nat.pow_pos (by decide : 0 < 2))
  have h : 1 < base n ^ (2^a) :=
    Nat.one_lt_pow (by exact Nat.ne_of_gt (Nat.pow_pos (by decide))) hb
  have hz : (2 : ZMod p) ≠ 0 := by
    simpa using nz_of_lt (by decide : 0 < 2) (lt_of_le_of_lt (show 2 ≤ base n^(2^a) from h) large)
  have nz : (1 : ZMod p) + 1 ≠ 0 := by rwa [one_add_one_eq_two]
  simpa [one_add_one_eq_two] using field_weight 1 nz b

theorem weighted_point (large : base n ^ (2^a) < p) (c : Bits a) (w : Bits n) :
    scale a n p * eval (probe a n p) (indicator (Sum.elim c w)) =
      (base n : ZMod p) ^ index c := by
  have exp : eval (probe a n p) (indicator (Sum.elim c w)) =
      ∏ j, weight (probe a n p j) (Sum.elim c w j) := by
    change eval (probe a n p) (∏ j, if Sum.elim c w j then X j else 1 + C (-1 : ZMod p) * X j) = _
    rw [map_prod]
    apply prod_congr rfl
    intro j _
    cases Sum.elim c w j <;> simp [weight]
  rw [exp, Fintype.prod_sum_type,scale,mul_mul_mul_comm]
  have tail : (2 : ZMod p)^n * (∏ j : Fin n, weight (1/2 : ZMod p) (w j)) = 1 := by
    have eq : (2:ZMod p)^n = ∏ _ : Fin n, (2:ZMod p) := by simp
    rw [eq,← prod_mul_distrib]
    exact prod_eq_one (fun j _ => half large (w j))
  simp only [probe, Sum.elim_inl, Sum.elim_inr]
  rw [tail, mul_one, ← prod_mul_distrib, index, ← prod_pow_eq_pow_sum]
  apply prod_congr rfl
  intro j _
  rw [field_weight _ (ratio_ok large j)]
  cases c j <;> simp [ratio]

theorem scaled_eval (large : base n ^ (2^a) < p) (T : Matrix a n)
    (P : MvPolynomial (Wire a n) (ZMod p)) (low : ∀ i, degreeOf i P ≤ 1) (ok : Represents T P) :
    scale a n p * eval (probe a n p) P = (packed (base n) (count T) : ZMod p) := by
  have same : ∀ b : Wire a n → Bool, eval (vertex b) P = eval (vertex b) (table T) := by
    intro b
    let c := fun i => b (Sum.inl i)
    let w := fun j => b (Sum.inr j)
    have e : b = Sum.elim c w := by funext i; cases i <;> rfl
    rw [e,ok,table_represents T]
  rw [multilinear_agree P (table T) low (table_low T) same,table,map_sum,mul_sum,packed,Nat.cast_sum]
  apply sum_congr rfl
  intro c _
  rw [map_sum,mul_sum]
  simp_rw [weighted_point large]
  simp [count]

def readCounts (a n p : ℕ) (v : ZMod p) (c : Bits a) : ℕ :=
  (scale a n p * v).val / base n ^ index c % base n

theorem all_counts (large : base n ^ (2^a) < p) (T : Matrix a n)
    (P : MvPolynomial (Wire a n) (ZMod p)) (low : ∀ i, degreeOf i P ≤ 1) (ok : Represents T P) :
    readCounts a n p (eval (probe a n p) P) = count T := by
  have pos : 0 < base n := Nat.succ_pos _
  have small := lt_of_lt_of_le (packed_lt pos (count T) (count_lt T)) large.le
  funext c
  rw [readCounts,scaled_eval large T P low ok, ZMod.val_natCast_of_lt small, unpack pos _ (count_lt T)]

theorem all_live (large : base n ^ (2^a) < p) (T : Matrix a n)
    (P : MvPolynomial (Wire a n) (ZMod p)) (low : ∀ i, degreeOf i P ≤ 1) (ok : Represents T P)
    (c : Bits a) :
    0 < readCounts a n p (eval (probe a n p) P) c ↔ ∃ w, T c w = true := by
  rw [all_counts large T P low ok,count,witnesses,card_pos]
  simp [Finset.Nonempty]

end
end BarrierRoundTrip.ExtensionBound.CountRead

#print axioms BarrierRoundTrip.ExtensionBound.CountRead.table_low
#print axioms BarrierRoundTrip.ExtensionBound.CountRead.table_represents
#print axioms BarrierRoundTrip.ExtensionBound.CountRead.weighted_point
#print axioms BarrierRoundTrip.ExtensionBound.CountRead.all_counts
#print axioms BarrierRoundTrip.ExtensionBound.CountRead.all_live
