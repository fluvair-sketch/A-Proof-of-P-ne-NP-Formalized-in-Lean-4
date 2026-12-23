module
import all Complexitylib.Models.TuringMachine.Composition.Internal.Tail
import Complexitylib.Models.TuringMachine.OutputBounds
import Complexitylib.Models.TuringMachine.Combinators.RetargetCompute.Internal
import Complexitylib.Models.TuringMachine.Composition.Internal.FirstPhase
public import Complexitylib.Classes.P.NormalForm
public import Complexitylib.Models.TuringMachine.Composition.Defs

public section
namespace PNPBlueprint.FixedAlternation.NativeSafety
open Complexity Complexity.TM

/-- Resume an actual non-initially-halted machine after its read-only input
has been put on a genuine physical virtual-input tape.  Only one real
computation of the source at the actual supplied y is needed. -/
private theorem exactStartedVirtual {n t : Nat} {M : TM n}
    {y w : List Bool} (hneq : M.qstart ≠ M.qhalt)
    {c : Cfg n M.Q} (hr : M.reachesIn t (M.initCfg y) c)
    (hh : M.halted c) (hout : c.output.HasOutput w) (realInput : Tape) :
    ∃ out u, u ≤ t ∧
      (retargetInputStarted M).reachesIn u (retargetInputStartedCfg M y realInput) out ∧
      (retargetInputStarted M).halted out ∧ out.output.HasOutput w := by
  cases hr with
  | zero => exact False.elim (hneq hh)
  | @step z mid u out hedge hrest =>
    have hm : mid = startedCfg M y hneq :=
      Option.some.inj (hedge.symm.trans (step_initCfg_startedCfg M y hneq))
    subst mid
    obtain ⟨hi,hw,ho⟩ := Tape.StartInvariant.step M (step_initCfg_startedCfg M y hneq)
      (Tape.StartInvariant.init_ofBool y) (fun _ => Tape.StartInvariant.init_nil)
      Tape.StartInvariant.init_nil
    obtain ⟨real',hs⟩ := retargetInput_reachesIn_of_reachesIn M hrest hi hw ho realInput
    refine ⟨retargetWrap M real' c,u,by omega,?_,hh,hout⟩
    rw [retargetInputStartedCfg_eq_retargetWrap_internal M y realInput hneq]
    exact retargetInputStarted_reachesIn_of_retargetInput_internal M hs

/-- Image-restricted physical sequential composition. No time bound for the
tail machine on other inputs is necessary: its real input is copied from
the first machine's computed output. -/
theorem physicalComposeOnImage {nf ng : Nat} (F : TM nf) (G : TM ng)
    {f g : List Bool → List Bool} {p : Polynomial Nat}
    (HF : F.ComputesInTime f p.eval) (hGneq : G.qstart ≠ G.qhalt)
    (H : ∀ x, ∃ c t, t ≤ 10*(f x).length+50 ∧
      G.reachesIn t (G.initCfg (f x)) c ∧ G.halted c ∧ c.output.HasOutput (g x)) :
    (compositionTM F G).ComputesInTime g (Polynomial.C 14 * p + Polynomial.C 61).eval := by
  intro desc
  let y := f desc
  obtain ⟨c,t,ht,hreachF,hhaltF,hrawOutput,hrawHead,
      hvirtual,hscratch,hinputInv,hinputHead,hworkBoundary,houtputParked⟩ :=
    compositionFirstTM_boundary_internal F ng HF desc
  obtain ⟨f',v,hv,hr,hh,ho⟩ := H desc
  have htail := compositionTailTM_hoareTime_of_virtualRun_internal
    (nf := nf) G (G := fun s => 10*s+50) y (p.eval desc.length+1)
    (fun out => out.HasOutput (g desc)) (fun ip => by
      obtain ⟨c',u,hu,hr',hh',ho'⟩ := exactStartedVirtual hGneq hr hh ho ip
      exact ⟨c',u,hu.trans hv,hr',hh',ho'⟩)
  obtain ⟨d,u,hu,hreachTail,hhaltTail,houtTail⟩ :=
    htail (transitionInput c.input) (fun i => transitionTape (c.work i))
      (transitionTape c.output) (by
        refine ⟨hrawOutput,(hworkBoundary _).1,?_,hvirtual,hscratch,houtputParked,hinputInv,hinputHead,?_⟩
        · change (transitionTape (c.work (compositionRawOutputIdx nf ng))).head ≤ p.eval desc.length+1
          omega
        · intro i; exact hworkBoundary (compositionPrefixIdx nf ng i))
  let first := compositionFirstTM F ng
  let tail := compositionTailTM nf ng G
  refine ⟨phase2Wrap first tail d,t+1+u,?_,?_,?_,?_⟩
  · have yl : y.length ≤ p.eval desc.length := TM.ComputesInTime.output_length_le HF desc
    simp
    omega
  · exact seqTM_reachesIn_of_reachesIn first tail hreachF hhaltF hreachTail
  · exact (phase2Wrap_halted_iff first tail d).2 hhaltTail
  · exact houtTail

end PNPBlueprint.FixedAlternation.NativeSafety
