import Difficulty

/-! # One more bit inside an old report fiber

Rows are the left labels, columns the right labels, in the order `false, true`.
Replay changes partners, not the records or their multiplicities.
-/
namespace Visibility
open Finset

def gap (i j : ℕ) := (i - j) + (j - i)

def replay (a b c d : ℕ) := min (a + b) (a + c) + min (c + d) (b + d)

theorem mismatch_eq (b c : ℕ) : b + c = gap b c + 2 * min b c := by
  unfold gap; omega

theorem replay_eq (a b c d : ℕ) : replay a b c d = a + d + 2 * min b c := by
  unfold replay; omega

theorem replay_add_gap (a b c d : ℕ) : replay a b c d + gap b c = a + b + c + d := by
  rw [replay_eq]; have := mismatch_eq b c; omega

theorem gap_eq_ones (b c d : ℕ) : gap b c = gap (c + d) (b + d) := by
  unfold gap; omega

section Reports
variable {S : Type*} [Fintype S] (a b c d : S → ℕ)

theorem sum_mismatch_eq : (∑ s, (b s + c s)) =
    (∑ s, gap (b s) (c s)) + 2 * ∑ s, min (b s) (c s) := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact sum_congr rfl fun _ _ => mismatch_eq _ _

/-- The gap is summed *inside* the old fibers: opposite biases cannot cancel. -/
theorem sum_replay_add_gap :
    (∑ s, replay (a s) (b s) (c s) (d s)) + (∑ s, gap (b s) (c s)) =
      ∑ s, (a s + b s + c s + d s) := by
  rw [← Finset.sum_add_distrib]
  exact sum_congr rfl fun _ _ => replay_add_gap _ _ _ _
end Reports

variable {I : Type*}

private theorem splitBit (s : Finset I) (f : I → Bool) :
    #(s.filter fun i => f i = false) + #(s.filter fun i => f i = true) = #s := by
  simpa only [Bool.not_eq_false] using
    card_filter_add_card_filter_not (s := s) (fun i => f i = false)

variable [Fintype I] (l r : I → Bool)

def cell (x y : Bool) := univ.filter fun i => l i = x ∧ r i = y
def agree := univ.filter fun i => l i = r i
def matchCount (e : Equiv.Perm I) := #(agree l (r ∘ e))
def optimum := replay #(cell l r false false) #(cell l r false true)
  #(cell l r true false) #(cell l r true true)

theorem row (x : Bool) : #(cell l r x false) + #(cell l r x true) =
    #(univ.filter fun i => l i = x) := by
  simpa only [cell, filter_filter] using splitBit (univ.filter fun i => l i = x) r

theorem col (x : Bool) : #(cell l r false x) + #(cell l r true x) =
    #(univ.filter fun i => r i = x) := by
  simpa only [cell, and_comm] using row r l x

theorem complement : optimum l r + gap #(univ.filter fun i => l i = true)
    #(univ.filter fun i => r i = true) = Fintype.card I := by
  rw [← row l r true, ← col l r true, ← gap_eq_ones, optimum, replay_add_gap,
    Nat.add_assoc (_ + _) _ _, row, row, splitBit, card_univ]

theorem agree_card : #(agree l r) = #(cell l r false false) + #(cell l r true true) := by
  rw [← splitBit (agree l r) l]
  apply congrArg₂ Nat.add
  all_goals
    apply congrArg Finset.card
    ext i
    simp only [agree, cell, mem_filter, mem_univ, true_and]
    cases l i <;> cases r i <;> simp

/-- Each matched label uses both a left record and a distinct right record. -/
theorem matches_le (e : Equiv.Perm I) : matchCount l r e ≤ optimum l r := by
  have bound (x : Bool) : #(cell l (r ∘ e) x x) ≤
      min (#(cell l r x false) + #(cell l r x true))
          (#(cell l r false x) + #(cell l r true x)) := by
    rw [row, col]
    refine le_min (card_le_card ?_) (card_le_card_of_injOn e ?_ e.injective.injOn)
    · intro i hi
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2.1⟩
    · intro i hi
      change i ∈ cell l (r ∘ e) x x at hi
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2.2⟩
  rw [matchCount, agree_card]
  exact Nat.add_le_add (bound false) (bound true)

/-- An optimal replay fixes every original agreement. Its only nontrivial
cycles pair a selected `01` with a selected `10`, exhausting the smaller cell. -/
theorem exists_optimal :
    ∃ e : Equiv.Perm I, matchCount l r e = optimum l r ∧
      (∀ i, l i = r i → e i = i) ∧ Function.Involutive e ∧
      ∃ s t : Finset I, s ⊆ cell l r false true ∧ t ⊆ cell l r true false ∧
        #s = min #(cell l r false true) #(cell l r true false) ∧ #t = #s ∧
        (∀ i ∈ s, e i ∈ t) ∧ (∀ i ∈ t, e i ∈ s) ∧ (∀ i, i ∉ s → i ∉ t → e i = i) := by
  classical
  let b := #(cell l r false true)
  let c := #(cell l r true false)
  obtain ⟨s, hs, cs⟩ := exists_subset_card_eq (s := cell l r false true) (min_le_left b c)
  obtain ⟨t, ht, ct⟩ := exists_subset_card_eq (s := cell l r true false) (min_le_right b c)
  have ls (i : I) (hi : i ∈ s) : l i = false ∧ r i = true := (mem_filter.mp (hs hi)).2
  have lt (i : I) (hi : i ∈ t) : l i = true ∧ r i = false := (mem_filter.mp (ht hi)).2
  have dis : Disjoint s t := by
    refine disjoint_left.mpr fun i hi hj => ?_
    cases (ls i hi).1.symm.trans (lt i hj).1
  let p : s ≃ t := Finset.equivOfCardEq (cs.trans ct.symm)
  let f (i : I) : I := if h : i ∈ s then ↑(p ⟨i, h⟩) else
    if h : i ∈ t then ↑(p.symm ⟨i, h⟩) else i
  have fs (i : I) (h : i ∈ s) : f i = ↑(p ⟨i, h⟩) := by simp [f, h]
  have ft (i : I) (h : i ∈ t) : f i = ↑(p.symm ⟨i, h⟩) := by
    have ns : i ∉ s := fun g => disjoint_left.mp dis g h
    simp [f, ns, h]
  have st (i : I) (h : i ∈ s) : f i ∈ t := by rw [fs i h]; exact (p ⟨i, h⟩).property
  have ts (i : I) (h : i ∈ t) : f i ∈ s := by rw [ft i h]; exact (p.symm ⟨i, h⟩).property
  have stay (i : I) (h : i ∉ s) (k : i ∉ t) : f i = i := by simp [f, h, k]
  have inv : Function.Involutive f := by
    intro i
    by_cases h : i ∈ s
    · rw [fs i h, ft _ (p ⟨i, h⟩).property]
      exact congrArg Subtype.val (p.symm_apply_apply ⟨i, h⟩)
    by_cases k : i ∈ t
    · rw [ft i k, fs _ (p.symm ⟨i, k⟩).property]
      exact congrArg Subtype.val (p.apply_symm_apply ⟨i, k⟩)
    · simp only [stay i h k]
  let e : Equiv.Perm I := ⟨f, f, inv, inv⟩
  have outside (i : I) (h : l i = r i) : i ∉ s ∧ i ∉ t := by
    constructor
    · intro hi; simp [(ls i hi).1, (ls i hi).2] at h
    · intro hi; simp [(lt i hi).1, (lt i hi).2] at h
  have fixed (i : I) (h : l i = r i) := stay i (outside i h).1 (outside i h).2
  refine ⟨e, ?_, fixed, inv, s, t, hs, ht, cs, ct.trans cs.symm, st, ts, stay⟩
  have hd : Disjoint (agree l r) (s ∪ t) := by
    refine disjoint_left.mpr fun i hi hj => ?_
    obtain ⟨u, v⟩ := outside i (mem_filter.mp hi).2
    exact (mem_union.mp hj).elim u v
  have sub : agree l r ∪ (s ∪ t) ⊆ agree l (r ∘ f) := by
    intro i hi
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    change l i = r (f i)
    rcases mem_union.mp hi with h | h
    · have g : l i = r i := (mem_filter.mp h).2
      rw [fixed i g, g]
    · rcases mem_union.mp h with k | k
      · exact (ls i k).1.trans (lt _ (st i k)).2.symm
      · exact (lt i k).1.trans (ls _ (ts i k)).2.symm
  have lower := card_le_card sub
  rw [card_union_of_disjoint hd, card_union_of_disjoint dis, cs, ct, agree_card] at lower
  apply le_antisymm (matches_le l r e)
  rw [optimum, replay_eq, two_mul]
  exact lower

end Visibility
