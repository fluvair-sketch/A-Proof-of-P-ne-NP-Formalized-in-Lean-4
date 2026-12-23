import PNP.SweepProgram
import PNP.SweepLower

/-!
# A concrete marked-origin simulation

A source configuration is represented with three symbols and three head flags
per cell. At a macro boundary the physical head is at zero. The six excursions
below use at most `12*j + 24` ticks at source time `j`; ending the run needs
two ticks. The bound and the conclusion use the original `MarkedSweep` type.
-/
namespace PNP.Sweep
open Complexity PNP.TriangleSimulation

variable (M : TM 1)

/-- Read all three scanned symbols before writing anything. -/
private theorem gather (c : Cfg 1 M.Q) {j : ℕ} (h : Within j c)
    (hne : c.state ≠ M.qhalt) :
    ∃ u ≤ 6*j+12, orbit (advance (machine (plan M))) u (code M c) =
        atOrigin (some (.editI (action M c))) (tracks c) := by
  let t := tracks c
  let step := advance (machine (plan M))
  let p : Job M.Q := .readI c.state
  let q : Job M.Q := .readW c.state c.input.read
  let r : Job M.Q := .readO c.state c.input.read (c.work 0).read
  obtain ⟨u,hu,eu⟩ := excursion (plan M) p t (k:=j) h.1
  obtain ⟨v,hv,ev⟩ := excursion (plan M) q t (k:=j) h.2.1
  obtain ⟨w,hw,ew⟩ := excursion (plan M) r t (k:=j) h.2.2
  change orbit step u (atOrigin (some p) t) = atOrigin (some q) (edited t 0 none .stay) at eu
  change orbit step v (atOrigin (some q) t) = atOrigin (some r) (edited t 1 none .stay) at ev
  change orbit step w (atOrigin (some r) t) =
      atOrigin (some (.editI (action M c))) (edited t 2 none .stay) at ew
  rw [edit_read] at eu ev ew
  have start : code M c = atOrigin (some p) t := by
    unfold code beginJob
    rw [ite_eq_right hne]
  refine ⟨(u+v)+w,by omega,?_⟩
  rw [start, orbit_add, orbit_add _ u v, eu, ev, ew]

/-- The stored transition persists through all three edits. -/
private theorem apply_three (c : Cfg 1 M.Q) (a : Action M.Q) {j : ℕ} (h : Within j c) :
    ∃ u ≤ 6*j+12, orbit (advance (machine (plan M))) u
      (atOrigin (some (.editI a)) (tracks c)) =
      atOrigin (beginJob M a.1) (editedAll (tracks c) a) := by
  let step := advance (machine (plan M))
  let p : Job M.Q := .editI a
  let q : Job M.Q := .editW a
  let r : Job M.Q := .editO a
  let t := tracks c
  let t₁ := edited t 0 p.write p.dir
  let t₂ := edited t₁ 1 q.write q.dir
  have wHead : (t₁ 1).head ≤ j := by
    have hw : t₁ 1 = c.work 0 := by simp [t₁,t,edited,tracks]
    rw [hw];exact h.2.1
  have oHead : (t₂ 2).head ≤ j := by
    have ho : t₂ 2 = c.output := by simp [t₂,t₁,t,edited,tracks]
    rw [ho];exact h.2.2
  obtain ⟨u,hu,eu⟩ := excursion (plan M) p t (k:=j) h.1
  obtain ⟨v,hv,ev⟩ := excursion (plan M) q t₁ (k:=j) wHead
  obtain ⟨w,hw,ew⟩ := excursion (plan M) r t₂ (k:=j) oHead
  change orbit step u (atOrigin (some p) t) = atOrigin (some q) t₁ at eu
  change orbit step v (atOrigin (some q) t₁) = atOrigin (some r) t₂ at ev
  change orbit step w (atOrigin (some r) t₂) = atOrigin (beginJob M a.1) (editedAll t a) at ew
  refine ⟨(u+v)+w,by omega,?_⟩
  change orbit step (u+v+w) (atOrigin (some p) t) = _
  rw [orbit_add,orbit_add _ u v,eu,ev,ew]

theorem macro_correct {c c' : Cfg 1 M.Q} {j : ℕ}
    (hs : M.step c = some c') (h : Within j c) :
    ∃ u ≤ 12*j+24, orbit (advance (machine (plan M))) u (code M c) = code M c' := by
  obtain ⟨u,hu,eu⟩ := gather M c h (TM.state_ne_qhalt_of_step hs)
  obtain ⟨v,hv,ev⟩ := apply_three M c (action M c) h
  obtain ⟨state,tapes⟩ := update_correct M hs
  refine ⟨u+v,by omega,?_⟩
  rw [orbit_add,eu,ev,state,tapes]
  rfl

end PNP.Sweep

namespace PNP.ClockBridge
open Complexity PNP.TriangleSimulation PNP.Sweep

/-- Each source transition is expanded into six bounded excursions by a
single finite controller. The existential table precedes the input and clock. -/
theorem markedSweep : MarkedSweep := by
  intro M
  let C := Sweep.machine (plan M)
  obtain ⟨L,sim⟩ := lower C
  refine ⟨L,?_⟩
  intro w t c hr hh
  obtain ⟨s,hs,hpos,hout⟩ := sweep_time M C (code M) (init_correct M)
    (macro_correct M) (finish_correct M) w t c hr hh
  exact ⟨s,hs,sim w s _ hpos hout⟩

open scoped Classical in
theorem captured_of_mem_P {L : Complexity.Language} (h : L ∈ Complexity.P) :
    ∃ k, CapturedAt k (fun w => decide (w ∈ L)) :=
  captured_of_mem_P_of_sweep markedSweep h

end PNP.ClockBridge
