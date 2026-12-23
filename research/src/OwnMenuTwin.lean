import OwnMenuEdge
import OwnRealZero

/-! Two different control states on the very same clock, addresses
and old letters. Exactly one of them occurs on the negative run.
A true and a spurious write are distinguished before and after the
operation; the coincidence in the checker is not state equality. -/
namespace CoastlineQ.Own.Menu
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open Coast.Native (Bits viewCell viewMeta)
open Quant
open RealAuthor (sourceMachine)
open scoped Classical
noncomputable section

variable {j : ℕ} (A : TM j) (q : (machine A).toTM.Q) (x : Qualified A)
  {τ s B n : ℕ} {T L : ℕ → ℕ}

theorem reject (src : Captures A q) (run : Pace.Exact (question L) A T)
    (e : Entry A q x τ s B) :
    ∃ f, A.reachesIn (T (length A x)) (A.initCfg ((family A).packet x)) f ∧
      A.halted f ∧ f.output.cells 1=Γ.zero := by
  obtain ⟨f,r,h,_,yes,no⟩ := run ((family A).packet x)
  refine ⟨f,r,h,no fun accept => ?_⟩
  obtain ⟨z,p,_,evt⟩ := src x.val _ e.padding (positive A run ((family A).packet x)) f r h (yes accept)
  exact e.outside _ z p evt.1

theorem different (v : (machine A).toTM.Q) (ne : v≠q)
    (wide : Time.ready j A≤length A x) (time : s<(packet A x).d) (dir : Bool) :
    nodeKey A v x s dir≠nodeKey A q x s dir := by
  intro same
  have c := (Coast.Native.injective (raw:=machine A) (Own.legal A x).1.fit
    (fit A v x wide time dir) (fit A q x wide time dir) same).2.1
  exact ne (congrArg Coast.Native.Meta.state c)

structure Real (s : ℕ) (z : Cfg 1 (machine A).toTM.Q) : Prop where
  path : (machine A).toTM.reachesIn s (packet A x).cfg z
  ctrl : viewMeta z=metaAt A q
  work : (z.work 0).read=Γ.zero
  out : z.output.read=Γ.ofBool (((family A).packet x)[0]?.getD false)
  vote : ((machine A).toTM.δ z.state z.input.read
    (fun _ => (z.work 0).read) z.output.read).2.1 0=Γw.zero
  actual : ∃ z', (machine A).toTM.step z=some z' ∧ (z'.work 0).cells (verdictAddr j)=Γ.zero

theorem truth {z : Cfg 1 (machine A).toTM.Q} (real : Real A q x s z)
    (wide : Time.ready j A≤length A x) (time : s<(packet A x).d)
    (C : RawCircuit) (cand : candidate (packet A x) C) (dir : Bool) :
    Binary.observe C (nodeKey A q x s dir)=true := by
  obtain ⟨_,step,_⟩ := real.actual
  have g := Own.legal A x
  have hit := Reach.must g.1 g.2 cand real.path time.le (TM.state_ne_qhalt_of_step step)
    _ (distinct j dir) (fit A q x wide time dir).2.2.2.2
  have head : (z.work 0).head=verdictAddr j := congrArg Coast.Native.Meta.workHead real.ctrl
  have home : z.output.head=1 := congrArg Coast.Native.Meta.outHead real.ctrl
  have w := real.work
  have o := real.out
  rw [Tape.read,head] at w
  rw [Tape.read,home] at o
  have values : (fun i => viewCell z (addr j dir i))=ink ((family A).packet x) dir := by
    funext i
    cases dir <;> fin_cases i <;> first | exact w | exact o
  erw [real.ctrl,values] at hit
  exact hit

def Zeros :=
  ∀ (d t : ℕ), 0<d → 0<t → ∀ f,
    A.reachesIn t (A.initCfg (Shore.page A d)) f → A.halted f → f.output.cells 1=Γ.zero →
    ∃ z, (machine A).toTM.reachesIn (RealAuthor.whenAt A d t) (Finish.checkpoint A d) z ∧
      viewMeta z=metaAt A q ∧ (z.work 0).read=Γ.zero ∧
      ((machine A).toTM.δ z.state z.input.read
        (fun _ => (z.work 0).read) z.output.read).2.1 0=Γw.zero ∧
      ∃ y, (machine A).toTM.step z=some y ∧ (y.work 0).cells (verdictAddr j)=Γ.zero

theorem fixed_zeros (M : TM j) : Zeros (sourceMachine M) (RealZero.fixed M) :=
  fun d _ big pos _ path halt no => RealZero.fixed_read M d big pos path halt no

theorem real (v : (machine A).toTM.Q) (run : Pace.Exact (question L) A T)
    (src : Captures A q) (neg : Zeros A v)
    (e : Entry A q x τ (moment A T n) B) (len : length A x=n) :
    ∃ z, Real A v x (moment A T n) z := by
  obtain ⟨f,r,h,no⟩ := reject A q x src run e
  have pos := positive A run (Shore.page A x.val)
  obtain ⟨z,path,ctrl,work,command,y,step,zero⟩ := neg x.val _ e.padding pos f r h no
  have home : z.output.head=1 := congrArg Coast.Native.Meta.outHead ctrl
  have out := RealOutput.page A x.val path (TM.state_ne_qhalt_of_step step)
  change (Shore.page A x.val).length=n at len
  have clock := stamp_eq A T len (by rw [←len];exact pos)
  rw [clock] at path
  exact ⟨z,path,ctrl,work,by rw [Tape.read,home];exact out,command,y,step,zero⟩

end
end CoastlineQ.Own.Menu
#print axioms CoastlineQ.Own.Menu.different
#print axioms CoastlineQ.Own.Menu.truth
#print axioms CoastlineQ.Own.Menu.real
