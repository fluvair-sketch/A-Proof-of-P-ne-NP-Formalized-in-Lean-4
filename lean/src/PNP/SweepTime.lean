import PNP.SweepBase

/-! Quadratic time bound for the simulation of a halting three-head run. -/
namespace PNP.Sweep

open Complexity
open PNP.TriangleSimulation (Word orbit orbit_add)

/-- All three source heads lie in the prefix ending at cell `j`. -/
def Within {Q : Type} (j : ℕ) (c : Cfg 1 Q) : Prop :=
  c.input.head ≤ j ∧ (c.work 0).head ≤ j ∧ c.output.head ≤ j

private theorem within_step (M : TM 1) {c c' : Cfg 1 M.Q} {j : ℕ}
    (hs : M.step c = some c') (hj : Within j c) : Within (j + 1) c' := by
  have hne := TM.state_ne_qhalt_of_step hs
  simp only [TM.step, ite_eq_right hne, Option.some.injEq] at hs
  rw [← hs]
  exact ⟨Nat.le_trans (Tape.head_move_le _ _) (Nat.succ_le_succ hj.1),
    Nat.le_trans (Tape.head_writeAndMove_le _ _ _) (Nat.succ_le_succ hj.2.1),
    Nat.le_trans (Tape.head_writeAndMove_le _ _ _) (Nat.succ_le_succ hj.2.2)⟩

private theorem potential_step (j : ℕ) :
    16 * (j + 1) ^ 2 + (12 * j + 24) ≤ 16 * (j + 2) ^ 2 := by
  simp only [pow_two, Nat.add_mul, Nat.mul_add]
  omega

/-- Each source step costs at most the increase in the quadratic potential.
Its initial value also covers the two final steps needed to read the result. -/
theorem sweep_time {Q A : Type} (M : TM 1) (P : Controller Q A)
    (code : Cfg 1 M.Q → Frame Q A)
    (init : ∀ w, initial P w = code (M.initCfg w))
    (macroStep : ∀ {c c' : Cfg 1 M.Q} {j : ℕ}, M.step c = some c' → Within j c →
      ∃ u ≤ 12 * j + 24, orbit (advance P) u (code c) = code c')
    (finish : ∀ c : Cfg 1 M.Q, M.halted c → (orbit (advance P) 2 (code c)).pos = 0 ∧
      P.result (orbit (advance P) 2 (code c)).q = some (decide (c.output.cells 1 = Γ.one)))
    (w : Word) (t : ℕ) (c : Cfg 1 M.Q) (h : M.reachesIn t (M.initCfg w) c)
    (hh : M.halted c) :
    ∃ s ≤ 16 * (t + 1) ^ 2, (orbit (advance P) s (initial P w)).pos = 0 ∧
      P.result (orbit (advance P) s (initial P w)).q = some (decide (c.output.cells 1 = Γ.one)) := by
  have simulate (n : ℕ) (a : Cfg 1 M.Q) (j : ℕ) (hr : M.reachesIn n a c)
      (hj : Within j a) : ∃ u, 16 * (j + 1) ^ 2 + u ≤ 16 * (j + n + 1) ^ 2 ∧
        orbit (advance P) u (code a) = code c := by
    induction n generalizing a j with
    | zero =>
      rw [TM.reachesIn_zero_iff.mp hr]
      exact ⟨0, Nat.le_refl _, rfl⟩
    | succ n ih =>
      obtain ⟨b, hab, hbc⟩ := TM.reachesIn_succ_iff.mp hr
      obtain ⟨u, hu, eu⟩ := macroStep hab hj
      obtain ⟨v, hv, ev⟩ := ih b (j + 1) hbc (within_step M hab hj)
      refine ⟨u + v, ?_, ?_⟩
      · rw [Nat.add_right_comm j 1 n] at hv
        rw [← Nat.add_assoc]
        refine Nat.le_trans (Nat.add_le_add ?_ (Nat.le_refl v)) hv
        exact Nat.le_trans (Nat.add_le_add (Nat.le_refl _) hu) (potential_step j)
      · rw [orbit_add, eu, ev]
  have h₀ : Within 0 (M.initCfg w) := ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩
  obtain ⟨u, hu, eu⟩ := simulate t (M.initCfg w) 0 h h₀
  rw [Nat.zero_add t] at hu
  refine ⟨u + 2, ?_, ?_⟩
  · change 16 + u ≤ 16 * (t + 1) ^ 2 at hu
    omega
  · rw [orbit_add, init w, eu]
    exact finish c hh

end PNP.Sweep
