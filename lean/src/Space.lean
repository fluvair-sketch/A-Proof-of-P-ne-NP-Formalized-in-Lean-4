import SecondSwap

/-! Fix the board selection before the public tests and the clock.
No negative lift is required at the original input. -/
namespace SecondExchange
open CheckedMenu LivePairs FixedTests FullExterior TimeLimit Filter
open scoped Classical
noncomputable section
variable {m : ℕ}

theorem weaken {k l : ℕ} (le : k ≤ l) {q : Query} {A : Panel m}
    (h : Square l q A) : Square k q A :=
  ⟨h.1, lower_obs le h.2.1, h.2.2.1, fun i j t => lower le (h.2.2.2 i j t)⟩

private theorem short_words (n : ℕ) :
    ∃ s : Finset (List Bool), ∀ w : List Bool, w.length ≤ n → w ∈ s := by
  induction n with
  | zero =>
    refine ⟨{[]}, fun w h => ?_⟩
    exact Finset.mem_singleton.mpr (List.length_eq_zero_iff.mp (by omega))
  | succ n ih =>
    obtain ⟨s,ok⟩ := ih
    refine ⟨insert [] (s.image (List.cons false) ∪ s.image (List.cons true)), ?_⟩
    rintro (_|⟨b,w⟩) h
    · exact Finset.mem_insert_self _ _
    · have mem := ok w (by simpa using h)
      apply Finset.mem_insert_of_mem
      cases b
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨w,mem,rfl⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨w,mem,rfl⟩)

/-- At any fixed bound all short witnesses can be tried by one FP program. -/
private theorem short_solver (k : ℕ) :
    ∃ f : Program, ∀ q : Query, yes q → ¬good f q → k ≤ q.1.length + 1 := by
  obtain ⟨s,words⟩ := short_words k
  let constW : List Bool → Program := fun w => ⟨fun _ => w, Complexity.constFn_mem_FP w⟩
  obtain ⟨f,h⟩ := dominate (s.image constW)
  refine ⟨f, ?_⟩
  rintro q ⟨w,hw,hp⟩ bad
  by_contra! lt
  have mem := words w ((Complexity.SAT.ThreeSAT.witness_length_le _ _ hw).trans lt.le)
  exact h q bad _ (Finset.mem_image.mpr ⟨w,mem,rfl⟩) ⟨hw,hp⟩

/-- This is a proof-side selection. It need not be FP or be known to a
public observer. Maximizing only up to a finite cap avoids a uniformity
assumption on the rate at which the usable level grows. -/
private theorem choose_once (m : ℕ) :
    ∃ A : Query → Panel m, ∀ q k, k ≤ q.1.length + 1 →
      (∃ p : Panel m, Square k q p) → Square k q (A q) := by
  have one (q : Query) : ∃ a : Panel m, ∀ k, k ≤ q.1.length+1 →
      (∃ p : Panel m, Square k q p) → Square k q a := by
    let P := fun k => ∃ p : Panel m, Square k q p
    let b := Nat.findGreatest P (q.1.length+1)
    by_cases h : P b
    · obtain ⟨a,e⟩ := h
      exact ⟨a,fun k le ok => weaken (Nat.le_findGreatest (P:=P) le ok) e⟩
    · exact ⟨fun _ _ => [], fun _ le ok => (h (Nat.findGreatest_spec le ok)).elim⟩
  choose A h using one
  exact ⟨A,h⟩

def dark (S : Finset Program) (q : Query) (A : Panel m) :=
  ∀ i j, miss S (cell q A i j)

theorem dark_level (hm : 0 < m) (S : Finset Program) :
    ∃ l, ∀ k ≥ l, ∀ q (A : Panel m), Square k q A → dark S q A := by
  obtain ⟨l,cutoff⟩ := ObservationAxis.receipt S
  refine ⟨l, fun k ge q A sq i j => ?_⟩
  by_cases eq : j=i
  · subst j
    obtain ⟨b,ne⟩ : ∃ b : Slot m, i ≠ b := by
      cases i with
      | none => exact ⟨some ⟨0,hm⟩, by simp⟩
      | some t => exact ⟨none, by simp⟩
    exact cutoff k ge (cell q A i i,cell q A b i)
      ⟨((sq.1 i).2 i).mpr rfl, mt ((sq.1 b).2 i).mp ne⟩ (sq.2.2.2 i b i)
  · exact fun f _ ok => eq (((sq.1 i).2 j).mp (sound f _ ok))

/-- The second exchange modulo sets covered by ONE checked FP program.
One selector works for all k, all finite menus and all temporal lifts. -/
def Weaves (A : Query → Panel m) := ∀ (k : ℕ) (S : Finset Program),
  ∃ f : Program, ∀ q, yes q → ¬good f q →
    miss S q ∧ Square k q (A q) ∧ dark S q (A q)

theorem uniform (hm : 0 < m) : ∃ A : Query → Panel m, Weaves A := by
  obtain ⟨A,pick⟩ := choose_once m
  refine ⟨A, fun k S => ?_⟩
  obtain ⟨l,cutoff⟩ := dark_level hm S
  let n := max k l
  obtain ⟨g,build⟩ := finite_square hm n
  obtain ⟨b,cap⟩ := short_solver n
  obtain ⟨f,all⟩ := dominate (insert g (insert b S))
  refine ⟨f, fun q live bad => ?_⟩
  have lost := all q bad
  have small := cap q live (lost b (by simp))
  have sq := pick q n small (build q live (lost g (by simp)))
  exact ⟨fun t ht => lost t (by simp [ht]), weaken (le_max_left k l) sq,
    cutoff n (le_max_right k l) _ _ sq⟩

theorem along {A : Query → Panel m} (w : Weaves A) {u : Lift} (d : defect u)
    (k : ℕ) (S : Finset Program) :
    ∀ᶠ q in u, miss S q ∧ Square k q (A q) ∧ dark S q (A q) := by
  obtain ⟨f,work⟩ := w k S
  have lost : ∀ᶠ q in u, ¬good f q :=
    Ultrafilter.compl_mem_iff_notMem.mpr (show NoRepair.win f ∉ u from fun e => d.2 ⟨f,e⟩)
  exact ((show ∀ᶠ q in u, yes q from d.1).and lost).mono fun q h => work q h.1 h.2

/-- The root and the original reference sheet are unchanged. The sheet
need not extend every alternative prefix. It is not supplied to the policy. -/
theorem on_sheet {A : Query → Panel m} (w : Weaves A) {u : Lift} (d : defect u)
    {h : FixedSheet.Joint} (over : FixedSheet.over h u) (k : ℕ) (S : Finset Program) :
    ∀ᶠ r in (h : Filter FixedSheet.Row), Follow.Ext r.1 r.2 ∧ miss S r.1 ∧
      Square k r.1 (A r.1) ∧ dark S r.1 (A r.1) := by
  have present := along w d k S
  rw [← over.1] at present
  have alive : ∀ᶠ r in (h : Filter FixedSheet.Row), Follow.Ext r.1 r.2 := by
    simpa [FixedSheet.holds,LiveFork.append] using over.2
  exact alive.and present

/-- An entire column has one exterior P profile. Its diagonal is
positive and every off-diagonal entry is negative, over the very same u. -/
def entryLift (u : Lift) (A : Query → Panel m) (i j : Slot m) : Lift :=
  u.map fun q => cell q (A q) i j

theorem opposite_column {A : Query → Panel m} (w : Weaves A) {u : Lift} (d : defect u)
    (i j : Slot m) (ne : i ≠ j) :
    opposed (entryLift u A i i) (entryLift u A j i) := by
  have real := (along w d 0 ∅).mono (fun _ e => e.2.1.1)
  refine ⟨?_,?_,?_⟩
  · funext T
    apply decide_eq_decide.mpr
    obtain ⟨k,h⟩ := (FixedTests.test_iff _).mp T.property
    change (∀ᶠ q in u, packed (cell q (A q) i i) ∈ T.val) ↔
      (∀ᶠ q in u, packed (cell q (A q) j i) ∈ T.val)
    apply eventually_congr
    exact (along w d k ∅).mono fun q e => decide_eq_decide.mp
      (h.constant_on_types (u:=packed (cell q (A q) i i)) (v:=packed (cell q (A q) j i))
        (e.2.1.2.2.2 i j i))
  · exact real.mono (fun _ e => ((e i).2 i).mpr rfl)
  · intro yesOff
    obtain ⟨_,r,a⟩ := (real.and (show ∀ᶠ q in u, yes (cell q (A q) j i) from yesOff)).exists
    exact ne (((r j).2 i).mp a)

end
end SecondExchange

#print axioms SecondExchange.swap
#print axioms SecondExchange.finite_square
#print axioms SecondExchange.uniform
#print axioms SecondExchange.on_sheet
#print axioms SecondExchange.opposite_column
