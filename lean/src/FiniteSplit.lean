import ReverseSignature

/-! # Isolating finitely many queries by one signature level -/

namespace FiniteSplit

open Complexity PNP

abbrev Q := List Bool × List Bool

def sig (k : ℕ) (q : Q) := SolverImage.key k q.1 q.2

/-- Equality with a fixed word is decided by a one-bit polynomial-time flag. -/
private theorem singleton_mem_P (w : List Bool) : {z : List Bool | z = w} ∈ P := by
  have flag : (fun z => Cobham.eqFlag z w) ∈ FP :=
    eqFlagFn_mem_FP id_mem_FP (constFn_mem_FP w)
  have bound : ∀ z, (Cobham.eqFlag z w).length ≤ 1 := by
    intro z
    rcases Cobham.eqFlag_flag z w with h | h <;> simp [h]
  apply FPPred.mem_P
  exact (FPPred.of_bounded_key flag bound (fun s => s = [true])).of_iff
    fun z => Cobham.eqFlag_eq_true_iff z w

/-- The level depends on the fixed query, not on its competitor. -/
theorem isolate (x : Q) : ∃ k, ∀ y : Q, sig k y = sig k x → y = x := by
  obtain ⟨k, cap⟩ := ClockBridge.captured_of_mem_P_of_sweep ClockBridge.markedSweep
    (singleton_mem_P (pair x.1 x.2))
  refine ⟨k, ?_⟩
  intro y same
  have eq : pair y.1 y.2 = pair x.1 x.2 := by
    simpa using cap.constant_on_types (u := pair y.1 y.2) (v := pair x.1 x.2) same
  exact Prod.ext (by simpa only [pairFst_pair] using congrArg pairFst eq)
    (by simpa only [pairSnd_pair] using congrArg pairSnd eq)

theorem separates (x y : Q) (ne : x ≠ y) : ∃ k, sig k x ≠ sig k y := by
  obtain ⟨k, hk⟩ := isolate y
  exact ⟨k, fun same => ne (hk x same)⟩

/-- Equality at a finer level implies equality at every coarser level. -/
theorem sig_eq_of_le {k l : ℕ} (h : k ≤ l) {x y : Q} (same : sig l x = sig l y) :
    sig k x = sig k y := by
  obtain ⟨project, hp⟩ := TriangleSimulation.signature_refines h
  exact (hp (pair x.1 x.2)).symm.trans ((congrArg project same).trans (hp (pair y.1 y.2)))

/-- One level isolates every member of the finite set against all queries. -/
theorem isolate_finset (s : Finset Q) :
    ∃ k, ∀ x ∈ s, ∀ y : Q, sig k y = sig k x → y = x := by
  let level (x : Q) := Classical.choose (isolate x)
  refine ⟨s.sup level, ?_⟩
  intro x hx y same
  exact Classical.choose_spec (isolate x) y (sig_eq_of_le (Finset.le_sup (f := level) hx) same)

end FiniteSplit
