import KnotClock
import KnotFiber
import KnotRoute
import KnotFamily
import KnotCost

/-! One and the same forward row program, at the same source,
supplies the maximal address and the answer function. Show exactly
which presentation remains odd and which braid word is empty. -/
namespace KnotRoundTrip.Endpoint
open Complexity BarrierRoundTrip BarrierRoundTrip.Positive BarrierRoundTrip.Positive.Lap
open Stars (W)
open PNP
open scoped Classical
noncomputable section

def peak (g : W → W) (x : W) := g (pair x (VerifierLift.Loop.root x))
def answer (g : W → W) := answerWith (peak g)
def rowwise (g : W → W) := ∀ x a, g (pair x a) = VerifierLift.Loop.perm x a

theorem top {g : W → W} (eq : rowwise g) (x : W) : Thread.best x (peak g x) := by
  rw [peak,eq]
  exact VerifierLift.Loop.wrap x

theorem predecessor {g : W → W} (eq : rowwise g) :
    VerifierLift.Known.correct g ∧
    ∀ x, Obstruction.word (VerifierLift.Known.restricted g x) = [] := by
  have correct : VerifierLift.Known.correct g := by
    intro x a el
    rw [eq]
    exact VerifierLift.Known.perfect _ _ el
  refine ⟨correct,fun x => (Obstruction.equivalent correct x).1.mpr ?_⟩
  apply VerifierLift.Known.zero
  apply (VerifierLift.Loop.zero_debt g x).mpr
  intro a _ w
  rw [eq,VerifierLift.Loop.row]

theorem actual_solver {g : W → W} (fp : g∈FP) (eq : rowwise g) :
    RunsOn (fun _ => True) (answer g) := by
  have m : peak g ∈ FP :=
    mem_FP_comp (mem_FP_pair id_mem_FP (Shores.repeated_fp false)) fp
  exact timed (answer_fp m) (on_set fun x _ => top eq x)

theorem paid (s : Weaving.Supply) {f : W → W} (ok : Correct (fun _ => True) f) (x : W) :
    let u := LapPrice.joint s (ledger f x)
    u.precise (precision x) ∧ u.first.price (precision x)=fullPrice x ∧
    u.second.price (precision x)=0 ∧ u.charge (precision x)=fullPrice x := by
  have no : x ∉ missed f := by
    intro m
    obtain ⟨yes,no⟩ := (missed_iff f x).mp m
    exact no (ok.2 x trivial _ ((probe_yes x).mpr yes)).1
  obtain ⟨p,t,e,_,_⟩ := source_settlement s f x
  have ge := not_lt.mp (mt e.mp no)
  rw [ArithmeticTransfer.Joint.charge] at t
  refine ⟨p,?_,?_,t⟩ <;> omega

def record (s : Weaving.Supply) (g u : W → W) (x : W) :=
  let h := peak g x
  let w := answer g (pair x h)
  let bill := LapPrice.joint s (ledger (answer g) x)
  compiled x (u x) ∧ Thread.best x h ∧ yes x h ∧
  exhaustive x h w ∧ sent h w false=2 ∧ sent h w true=1 ∧
  parity (u x) h true=true ∧ parity (u x) h false=false ∧
  (∀ I : Together.Interval,
    I.alarm=I.stopwatch ∧
    Fiber.withErrors (sent h w) 1 I (FiberBalance.slot (-1) (FiberBalance.lane true)) ∧
    ¬markedLaw (sent h w) 1 I.alarm I.stopwatch) ∧
  (bill.precise (precision x) ∧ bill.first.price (precision x)=fullPrice x ∧
    bill.second.price (precision x)=0 ∧ bill.charge (precision x)=fullPrice x) ∧
  Obstruction.word (VerifierLift.Known.restricted g x)=[] ∧
  Shear.YB (VerifierLift.Known.restricted g x)

/-- The critical positive addresses and the empty error-link word have
different definitions. The same hypothesis produces both simultaneously. -/
theorem under_collapse (eq : P=NP) :
    ∃ (s : Weaving.Supply) (g back u : W → W), g ∈ FP ∧ back ∈ FP ∧ u ∈ FP ∧
      rowwise g ∧ (∀ x a, back (pair x (g (pair x a)))=a) ∧
      RunsOn (fun _ => True) (answer g) ∧ VerifierLift.Known.correct g ∧
      ∀ x, record s g u x := by
  obtain ⟨s⟩ := ArithmeticTransfer.supply_of_collapse eq
  obtain ⟨g,hg,k,hk,both⟩ := VerifierLift.Loop.uniform_iff.mpr eq
  have exactRow : rowwise g := fun x a => (both x a).1
  obtain ⟨u,hu,board⟩ := Positive.build
  have run := actual_solver hg exactRow
  obtain ⟨ok,blank⟩ := predecessor exactRow
  refine ⟨s,g,k,u,hg,hk,hu,exactRow,fun x a => ?_,run,ok,fun x => ?_⟩
  · rw [(both _ _).2,(both _ _).1,Equiv.symm_apply_apply]
  · have t := top exactRow x
    have hit := (Positive.terminal t).1
    have w := run.2.1.2 x trivial _ hit
    obtain ⟨l,r⟩ := actual_count t w.1
    have odd := unpaired (board x) t
    refine ⟨board x,t,hit,w,l,r,odd.2.1,odd.2.2.1,fun I => ?_,
      paid s run.2.1 x,blank x,?_⟩
    · exact ⟨I.totals,(Fiber.clean_return t w.1 I).1,sent_law t w.1 1 I⟩
    · exact (Link.vanishing ok x).1.mpr ((Obstruction.equivalent ok x).1.mp (blank x))

theorem boundary :
    NPComplete task ∧
    (ArithmeticTransfer.SourceTransfer ↔ Menu.Common) ∧
    (Menu.Common ↔ Obstruction.Forced) ∧
    (Obstruction.Forced ↔ P≠NP) ∧
    (Obstruction.NoLinks ↔ P=NP) ∧ (Obstruction.Small ↔ P=NP) :=
  ⟨Positive.complete,Menu.r1,Menu.together.trans Obstruction.separation.symm,
    Obstruction.separation,Obstruction.exact_iff,Obstruction.polynomial_iff⟩

end
end KnotRoundTrip.Endpoint
