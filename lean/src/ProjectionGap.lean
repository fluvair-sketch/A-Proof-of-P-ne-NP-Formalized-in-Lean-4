import Tapes

/-!
# No free unilateral control cylinder at full resolution

This is a necessary condition. It holds even if we allow a different mate
for every single stage of a proposed trajectory. A hole is a finite prefix
all of whose extensions fail, not an inverse-time or physics assumption.
-/
namespace ProjectionGap
open Complexity hiding Tape
open PNP LivePairs LiveFork FixedTests Tapes ReplayBarrier
open Filter Topology
open PNP.PrefixLanguage (Word)
open scoped Classical
noncomputable section
variable (M : Loom)

/-- Independently selectable local rewrites, possibly different by side
and by control. The program receives the unary index and current wire. -/
def Public := ∀ b a, ∃ f ∈ FP, ∀ n q,
  f (pair (List.replicate n true) (packed q)) = packed (M.step b a n q)

def targets (b : Bool) (n : ℕ) : Set Word :=
  {w | ∃ x : Duo, M.good x n ∧ packed (M.run b (x b) n) = w}

/-- Any fixed efficient single-side trajectory misses even the one-time
sets, despite allowing the mate and both histories to be chosen afresh. -/
theorem avoids (b : Bool) (k : ℕ) (x : ℕ → Word) (fast : Fast x) :
    ∃ i, x i ∉ targets M b (k+i) := by
  by_contra bad
  have all (i : ℕ) : x i ∈ targets M b (k+i) := Classical.byContradiction fun h => bad ⟨i,h⟩
  choose h active eq using all
  let y (i : ℕ) := packed (M.run (!b) (h i (!b)) (k+i))
  apply no_stream x y (fun i => M.level (k+i)) (fun i => (Nat.le_add_left _ _).trans (M.deep _)) _ _ fast
  · intro i
    rw [← eq i]
    have e := (active i).2
    cases b
    · exact e
    · exact e.symm
  · intro i j
    rw [← eq i]
    cases b
    · exact opposite ((active i).1 false) ((active j).1 true)
    · exact Ne.symm (opposite ((active j).1 false) ((active i).1 true))

def tail (u : Tape) (k : ℕ) (a : Bool) : Tape := fun i => if i < k then u i else a

theorem fast_tail (pub : Public M) (b : Bool) (u : Tape) (k : ℕ) (a : Bool) :
    Fast (fun i => packed (M.run b (tail u k a) (k+i))) := by
  obtain ⟨f,hf,rule⟩ := pub b a
  let clock := fun z : Word => List.replicate k true ++ pairFst z
  have hc : clock ∈ FP := Cobham.appendFn_mem_FP (constFn_mem_FP _) pairFst_mem_FP
  refine ⟨f ∘ (fun z => pair (clock z) (pairSnd z)),mem_FP_comp (mem_FP_pair hc pairSnd_mem_FP) hf,?_⟩
  intro n
  simp only [Function.comp_apply,clock,pairFst_pair,pairSnd_pair,← List.replicate_add]
  rw [rule,show k+(n+1)=k+n+1 by omega,Loom.run,tail,ite_eq_right (show ¬ k+n < k by omega)]

/-- The forbidden cylinder is explicit in shape: any given finite prefix
followed by a sufficiently long constant block. No efficiency is asserted
for computing how long the block must be. -/
theorem hole (pub : Public M) (b : Bool) (u : Tape) (k : ℕ) (a : Bool) :
    ∃ n ≥ k, ∀ y : Duo, agree (tail u k a) (y b) n → ¬ M.good y n := by
  obtain ⟨i,out⟩ := avoids M b k _ (fast_tail M pub b u k a)
  exact ⟨k+i,Nat.le_add_right _ _,fun y e ok =>
    out ⟨y,ok,congrArg packed (M.run_agree b e).symm⟩⟩

theorem no_tail (pub : Public M) (b : Bool) (u : Tape) (k : ℕ) (a : Bool) :
    tail u k a ∉ M.side b := by
  obtain ⟨n,_,out⟩ := hole M pub b u k a
  rintro ⟨y,h,eq⟩
  exact out y (fun i _ => congrFun eq.symm i) (h n)

/-- The compatible side projections are closed with empty interior in the
space of all control tapes. A claim about measure does not follow from this. -/
theorem nowhere (pub : Public M) (b : Bool) : interior (closure (M.side b)) = ∅ := by
  rw [(M.closed_side b).closure_eq]
  apply Set.eq_empty_of_forall_notMem
  intro u hu
  have conv : Tendsto (fun k => tail u k false) atTop (𝓝 u) := by
    refine tendsto_pi_nhds.mpr fun j => tendsto_nhds_of_eventually_eq ?_
    exact (eventually_gt_atTop j).mono (fun k h => ite_eq_left h)
  obtain ⟨k,mem⟩ := (conv.eventually (mem_interior_iff_mem_nhds.mp hu)).exists
  exact no_tail M pub b u k false mem
end
end ProjectionGap
