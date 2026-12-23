import OwnSweepStep

/-! Both tracks are actual segments of the same physical machine.
The negative track is reached from the original checkpoint. The
other is not, and all affordable observers still support its local
instructions for every index. -/
namespace CoastlineQ.Own.Sweep
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open Coast.Native (Bits viewMeta ActualTraceInv Addr Ink)
open Quant Backward AllBack
open RealAuthor (sourceMachine)
open SweepPath (frame)
open SweepReal (ctrl)
open scoped Classical
noncomputable section

variable {j Z H b : ℕ} (M : TM j) (x : Qualified (sourceMachine M))

theorem actual (track : Track (sourceMachine M) (ctrl M false) x.val Z H) (clock : H≤Z) :
    ∃ g, (∀ i≤H, g i=Γ.start ↔ i=0) ∧
      ∀ i≤H, (machine (sourceMachine M)).toTM.reachesIn (Z-i) (packet (sourceMachine M) x).cfg
        (frame M x false g i) := by
  let A := sourceMachine M
  obtain ⟨z,path,head⟩ := track H le_rfl
  have start := reachesIn_startInvariant (rawCompiler_checkpoint_run A (Shore.suffix x.val))
    (Tape.StartInvariant.init_ofBool _) (fun _ => Tape.StartInvariant.init_nil)
    Tape.StartInvariant.init_nil
  have work := (reachesIn_startInvariant path start.1 start.2.1 start.2.2).2.1 0
  let g := (z.work 0).cells
  have ok (i : ℕ) (_l : i≤H) : g i=Γ.start ↔ i=0 := by
    constructor
    · intro mark
      by_contra ne
      exact work.2 i (by omega) mark
    rintro rfl
    exact work.1
  have enter : (machine A).toTM.reachesIn (Z-H) (packet A x).cfg (frame M x false g H) := by
    have eq : z=frame M x false g H := SweepPath.identify M x false path head
    rw [←eq]; exact path
  refine ⟨g,ok,fun i h => ?_⟩
  rw [show Z-i=(Z-H)+(H-i) by omega]
  exact (machine A).toTM.reachesIn_trans enter (SweepPath.walk M x false g ok h le_rfl)

def History (Z H b : ℕ) :=
  let A := sourceMachine M
  let P := packet A x
  let n := length A x
  ∃ f g : ℕ → Γ, TapeChoice A (ctrl M true) x Z H b g ∧
    (∀ i≤H, (machine A).toTM.reachesIn (Z-i) P.cfg (frame M x false f i)) ∧
    (∀ i≤H, ∀ k ≤ i,
      (machine A).toTM.reachesIn (i-k) (frame M x true g i) (frame M x true g k) ∧
      (machine A).toTM.reachesIn (i-k) (frame M x false f i) (frame M x false f k)) ∧
    (∀ i, i+1≤H → ∃ e : Lineage.Row P,
      Edge P (Z-(i+1)) b (frame M x true g (i+1)) (frame M x true g i) e) ∧
    ∀ i≤H,
      (∀ (a : Addr) (w : Ink), ¬ActualTraceInv (machine A).toTM P.cfg (Z-i)
        (metaAt A (ctrl M true) i) a w) ∧
      key A (ctrl M false) n (Z-i) i≠key A (ctrl M true) n (Z-i) i ∧
      ∀ C, candidate P C → tally C≤b →
        Binary.observe C (key A (ctrl M false) n (Z-i) i)=true ∧
        Binary.observe C (key A (ctrl M true) n (Z-i) i)=true ∧
        point A (ctrl M true) x i (g i) (allowed C) Z

theorem history (wide : Time.ready (j+2) (sourceMachine M)≤length (sourceMachine M) x)
    (deadline : Z<(packet (sourceMachine M) x).d) (clock : H≤Z)
    (track : Track (sourceMachine M) (ctrl M false) x.val Z H)
    (choice : ∃ g, TapeChoice (sourceMachine M) (ctrl M true) x Z H b g) :
    History M x Z H b := by
  let A := sourceMachine M
  obtain ⟨g,tape⟩ := choice
  obtain ⟨f,marks,real⟩ := actual M x track clock
  refine ⟨f,g,tape,real,fun i l k h =>
    ⟨SweepPath.walk M x true g tape.marks h l,SweepPath.walk M x false f marks h l⟩,
    fun _ s => consecutive M x g tape wide deadline clock s,fun i l => ?_⟩
  have small := l.trans clock
  refine ⟨false_at A (ctrl M true) (ctrl M false) x track (SweepReal.ne M) l,
    different A (ctrl M true) (ctrl M false) x (SweepReal.ne M) wide deadline small,
    fun C ok p => ?_⟩
  exact ⟨true_at A (ctrl M false) x track (SweepReal.live M false) deadline.le l C ok,
    marker A (ctrl M true) x g tape l C ok p,individually A (ctrl M true) x g tape l C ok p⟩

end
end CoastlineQ.Own.Sweep
#print axioms CoastlineQ.Own.Sweep.actual
#print axioms CoastlineQ.Own.Sweep.history
