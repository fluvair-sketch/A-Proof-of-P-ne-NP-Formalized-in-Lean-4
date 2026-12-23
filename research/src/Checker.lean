import SameCenter
import Pooled
import TwinBoard

/-!
# The smallest pure cross-board Walsh defect

Rows are the two parents; columns are the two possible next bits. The two
row-wise predictors are allowed to depend on the row only for the control
experiment, never when measuring what the original reader can see.
-/
namespace Checker
open PNP LivePairs LiveFork SameCenter OnePoint Complexity
open scoped Classical
noncomputable section

abbrev Cell := Bool × Bool

def atRow (a : Pair) (r : Bool) := if r then a.2 else a.1
def cell (a : Pair) (i : Cell) : Query := child (atRow a i.1) i.2
def sign (i : Cell) : ℚ := if i.1 = i.2 then 1 else -1
def label (q : Query) : ℚ := if yes q then 1 else -1

def score {Y : Type} (W : Cell → Y) (f : Cell → ℚ) :=
  (∑ i, (Pooled.fit W f i)^2)/4

def swap (i : Cell) : Cell := (!i.1, i.2)

theorem swap_sign (i : Cell) : sign (swap i) = - sign i := by
  rcases i with ⟨b,c⟩
  cases b <;> cases c <;> norm_num [sign,swap]

theorem entries {a : Pair} (h : Cross a) (r b : Bool) :
    yes (child (atRow a r) b) ↔ b = r := by
  cases r
  · exact h.1.2 _
  · exact h.2.1.2 _

theorem labels {a : Pair} (h : Cross a) (i : Cell) : label (cell a i) = sign i := by
  simp only [label, cell, entries h,sign,eq_comm]

structure Matched {Y : Type} (W : Cell → Y) : Prop where
  horizontal : ∀ b, W (false,b) = W (true,b)
  distinct : W (false,false) ≠ W (false,true)

variable {Y : Type} {W : Cell → Y}

theorem column (h : Matched W) (i j : Cell) : W i = W j ↔ i.2 = j.2 := by
  have base (x : Cell) : W x = W (false,x.2) := by
    rcases x with ⟨b,c⟩
    cases b
    · rfl
    · exact (h.horizontal c).symm
  rw [base i,base j]
  have aux (b c : Bool) : W (false,b) = W (false,c) ↔ b=c := by
    cases b <;> cases c <;> simp [h.distinct,Ne.symm h.distinct]
  exact aux _ _

theorem orthogonal (h : Matched W) (d : Y → ℚ) : (∑ i, sign i * d (W i)) = 0 := by
  rw [Fintype.sum_prod_type]
  simp [sign,h.horizontal]
  ring

theorem pooled_zero (h : Matched W) (i : Cell) : Pooled.fit W sign i = 0 := by
  have e : (∑ j ∈ Pooled.cell W (W i), sign j) = 0 := by
    unfold Pooled.cell
    rw [Finset.sum_filter,Fintype.sum_prod_type]
    simp only [column h]
    rcases i with ⟨a,b⟩
    cases b <;> norm_num [Fintype.sum_bool,sign]
  unfold Pooled.fit Pooled.mean
  rw [e,zero_div]

theorem local_full (h : Matched W) : Pooled.loss (fun i => (i.1,W i)) sign = 0 := by
  apply (Pooled.zero_iff _ _).mpr
  intro i j e
  have eq := Prod.mk.inj e
  exact congrArg sign (Prod.ext eq.1 ((column h _ _).mp eq.2))

theorem energy (h : Matched W) :
    score W sign = 0 ∧ score (fun i => (i.1,W i)) sign = 1 ∧
      Pooled.loss W sign = 4 ∧ Pooled.loss (fun i => (i.1,W i)) sign = 0 := by
  have sq (i : Cell) : (sign i)^2 = 1 := by unfold sign;split <;> norm_num
  have total : (∑ i, (sign i)^2) = 4 := by
    simp only [sq,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    norm_num [Cell,Fintype.card_prod]
  have l := local_full h
  have e := Pooled.sum_sq_sub (fun i => (i.1,W i)) sign (fun _ => 0)
  simp only [sub_zero,l,zero_add,total] at e
  refine ⟨by simp [score,pooled_zero h],?_,?_,l⟩
  · unfold score
    rw [← e]; norm_num
  · simp only [Pooled.loss,pooled_zero h,sub_zero,total]

/-- Exactly two mistakes, even if the table does not choose a majority. -/
theorem two_errors (h : Matched W) (d : Y → Bool) :
    (∑ i : Cell, if (d (W i) = true ↔ i.2 = i.1) then 0 else 1) = (2 : ℕ) := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,h.horizontal]
  cases d (W (true,false)) <;> cases d (W (true,true)) <;> decide

/-- The two local tables disagree at BOTH names. -/
theorem local_tables (h : Matched W) (r : Bool) :
    ∃ d : Y → Bool, (∀ b, d (W (r,b)) = true ↔ b = r) ∧
      ∀ b, d (W (!r,b)) = true ↔ b ≠ (!r) := by
  refine ⟨fun y => decide (y = W (r,r)),?_,?_⟩
  · intro b
    simp only [decide_eq_true_eq,column h]
  · intro b
    simp only [decide_eq_true_eq,column h]
    cases b <;> cases r <;> decide

/-- A real output bit already in P distinguishes the two child positions. -/
theorem bit_level : ∃ K, ∀ k ≥ K, ∀ p q : Query, ∀ b c,
    view k (child p b) = view k (child q c) → b = c := by
  let L : Language := {w | w[w.length - 1]?.getD false = true}
  have test : L ∈ P := FPPred.mem_P (FPPred.getBit id_mem_FP
    ((UnaryFn.length id_mem_FP).sub (UnaryFn.const 1)))
  obtain ⟨K,cap⟩ := (FixedTests.test_iff _).mp test
  have dec (p : Query) (b : Bool) : @decide (FixedTests.packed (child p b) ∈ L)
      (Classical.propDecidable _) = b := by
    have eq : FixedTests.packed (child p b) = FixedTests.packed p ++ [b] :=
      (List.append_assoc (delimit p.1) p.2 [b]).symm
    rw [eq]
    have endbit (w : List Bool) : (w ++ [b])[(w ++ [b]).length - 1]?.getD false = b := by
      simp
    have iff : (FixedTests.packed p ++ [b] ∈ L) ↔ b = true := by
      change (_ = true ↔ _)
      rw [endbit]
    apply Bool.eq_iff_iff.mpr
    simpa only [decide_eq_true_eq] using iff
  refine ⟨K,?_⟩
  intro k le p q b c e
  exact (dec p b).symm.trans (((cap.mono le).constant_on_types
    (u:=FixedTests.packed (child p b)) (v:=FixedTests.packed (child q c)) e).trans (dec q c))

def names (k : ℕ) (a : Pair) (i : Cell) := view k (cell a i)

theorem synchronized : ArithmeticTransfer.SourceTransfer ↔
    ∃ K, ∀ k ≥ K, ∀ N, ∃ a, Cross a ∧ N < a.1.1.length ∧ same k a ∧ Matched (names k a) := by
  constructor
  · intro r1
    obtain ⟨z,hz⟩ := one_switch.mp r1
    obtain ⟨K,vis⟩ := bit_level
    refine ⟨K,fun k le N => ?_⟩
    obtain ⟨a,h,len,eq,children⟩ := square hz k N
    exact ⟨a,h,len,eq,children,fun e => Bool.false_ne_true (vis k le a.1 a.1 false true e)⟩
  · rintro ⟨K,h⟩
    apply LivePairs.levels.mpr
    intro k
    obtain ⟨a,ha,_,_,m⟩ := h (max K k) (le_max_left _ _) 0
    exact ⟨(child a.1 false,child a.2 false),⟨(ha.1.2 false).mpr rfl,
      fun hit => Bool.false_ne_true ((ha.2.1.2 false).mp hit)⟩,
      lower (le_max_right _ _) (m.horizontal false)⟩
end
end Checker
