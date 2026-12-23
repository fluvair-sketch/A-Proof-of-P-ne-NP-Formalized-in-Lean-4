import FWAfterEnd

/-!
Exact deterministic transitions up to halting, with no padded steps.
If an observation repeats, any extra data sufficient to reconstruct the
configuration must distinguish the visits. This counts possible data values
only. It imposes no charge per visit and does not bound access to the tapes.
-/
namespace FinalWeave.ParityHalt
open Complexity

variable {k H i j : ℕ} {M : TM k} {init finish x y : Cfg k M.Q}

/-- Removing a loop would give an earlier halt on the same deterministic run. -/
theorem no_repeat (run : M.reachesIn H init finish) (stop : M.halted finish)
    (first : M.reachesIn i init x) (later : M.reachesIn j init y)
    (lt : i < j) : x ≠ y := by
  intro eq
  have top := M.reachesIn_le_halt later run stop
  obtain ⟨z, pre, tail⟩ := TM.reachesIn_prefix_internal run top
  have xz : x = z := eq.trans (TM.reachesIn_right_unique later pre)
  rw [← xz] at tail
  have bound := M.reachesIn_le_halt run (M.reachesIn_trans first tail) stop
  omega

variable {ι α β : Type*}

/-- A single return after two steps forces a change outside the observation
    whenever the observation and the extra datum jointly determine the state. -/
theorem two_step_tag_ne (run : M.reachesIn H init finish) (stop : M.halted finish)
    (first : M.reachesIn i init x) (later : M.reachesIn (i+2) init y)
    {obs : Cfg k M.Q → α} {tag : Cfg k M.Q → β}
    (same : obs x = obs y)
    (recover : obs x = obs y → tag x = tag y → x = y) :
    tag x ≠ tag y :=
  fun e => no_repeat run stop first later (by omega) (recover same e)

/-- The observation and tag need determine the configuration only among
    these visits. The clock may select any distinct actual transition times. -/
theorem tag_injective (run : M.reachesIn H init finish) (stop : M.halted finish)
    {clock : ι → ℕ} {state : ι → Cfg k M.Q}
    (distinct : Function.Injective clock)
    (path : ∀ a, M.reachesIn (clock a) init (state a))
    {obs : Cfg k M.Q → α} {tag : ι → β}
    (same : ∀ a b, obs (state a) = obs (state b))
    (recover : ∀ a b, obs (state a) = obs (state b) → tag a = tag b → state a = state b) :
    Function.Injective tag := by
  intro a b e
  have eq := recover a b (same a b) e
  rcases lt_trichotomy (clock a) (clock b) with lt | equal | gt
  · exact (no_repeat run stop (path a) (path b) lt eq).elim
  · exact distinct equal
  · exact (no_repeat run stop (path b) (path a) gt eq.symm).elim

variable {n start bits : ℕ} {visits : Fin (n+1) → Cfg k M.Q}

/-- A single parity class sampled at start, start + 2, ..., start + 2n.
    Only adjacent returns in this class need be checked. -/
theorem period_two_injective (run : M.reachesIn H init finish) (stop : M.halted finish)
    (path : ∀ a : Fin (n+1), M.reachesIn (start + 2*a.val) init (visits a))
    {obs : Cfg k M.Q → α} {tag : Fin (n+1) → β}
    (period : ∀ a : Fin n, obs (visits a.castSucc) = obs (visits a.succ))
    (recover : ∀ a b, obs (visits a) = obs (visits b) → tag a = tag b → visits a = visits b) :
    Function.Injective tag := by
  have h0 : ∀ a, obs (visits 0) = obs (visits a) := by
    intro a
    induction a using Fin.induction with
    | zero => rfl
    | succ a ih => exact ih.trans (period a)
  refine tag_injective run stop (clock := fun a : Fin (n+1) => start + 2*a.val)
    (state := visits) ?_ path (obs := obs) (fun a b => (h0 a).symm.trans (h0 b)) recover
  intro a b h
  apply Fin.ext
  dsimp at h
  omega

/-- Capacity of a fixed-width binary tag on one such parity class. -/
theorem period_two_bits (run : M.reachesIn H init finish) (stop : M.halted finish)
    (path : ∀ a : Fin (n+1), M.reachesIn (start + 2*a.val) init (visits a))
    {obs : Cfg k M.Q → α} {tag : Fin (n+1) → Fin bits → Bool}
    (period : ∀ a : Fin n, obs (visits a.castSucc) = obs (visits a.succ))
    (recover : ∀ a b, obs (visits a) = obs (visits b) → tag a = tag b → visits a = visits b) :
    n + 1 ≤ 2^bits := by
  have inj := period_two_injective run stop path (obs := obs) (tag := tag) period recover
  simpa only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] using
    Fintype.card_le_of_injective tag inj

#print axioms no_repeat
#print axioms two_step_tag_ne
#print axioms tag_injective
#print axioms period_two_injective
#print axioms period_two_bits
end FinalWeave.ParityHalt
