import FWStopCross
import FWStopClock

/-! Price, physical release, kernel test, ordinary decision and final
    archive on a single instance from the original conditional source. -/
namespace FinalWeave.StopJoint
open Complexity Complexity.TM KnotRoundTrip.Next Coast.Native
open CoastlineQ.Own CoastlineQ.Own.Cube.OriginCut
open CoastlineQ.Own.Cube.Bundle (Trail Process Record)
open Feedback.Native (demand)
open PNP.Replay (Slot)
open PNP.Weaving (Supply)
open PNP.ArithmeticTransfer (Joint)
open Pairs (Input)
open _root_.Weave.OddCube (Corner origin)
open scoped Classical
noncomputable section
variable {u n j l : ℕ} {m : Cube.Machines} {q : Process m} {A : TM j}
    {B : Port.Board (3*u)} {p z : Bits} {R : Bits → Bits}

def charged (s : Supply) (r : Record q A l B) (P : Pairs p n)
    (f : Slot (3*u) → Input n) (z : Bits) :=
  ∀ t : ℕ, let S := Press.opened r t
    ∃ w : Joint s u, w.run=Press.replay s P z f S false ∧
      w.run.Zhat-w.run.F=Press.mask S ∧ StopCross.meets w S

theorem every_time (s : Supply) (r : Record q A l B) (pos : 0<u) (P : Pairs p n)
    (f : Slot (3*u) → Input n) (inj : Function.Injective f) (sat : z∈SAT.language) :
    charged s r P f z := by
  intro t S
  let run := Press.replay s P z f S false
  exact ⟨Allocate.allocate s run Sᶜ,rfl,
    (Press.run_total s P z f S false).trans (Press.observed s P z f S false inj sat),
    StopCross.one_cut s run pos S⟩

def physical (s : Supply) (r : Record q A l B) (P : Pairs p n)
    (f : Slot (3*u) → Input n) (e : Corner ↪ Slot (3*u)) (z : Bits) :=
  let pass := fun t =>
    SecondExchange.total K15Code.f (Press.sectionCube s P z f (Press.opened r t) false e)=1
  let j := r.clock r.last
  pass (j+2) ∧ ¬pass (j+1) ∧
    ∃ H c, (machine A).toTM.reachesIn H (Select.packet A l).cfg c ∧
      (machine A).toTM.halted c ∧ c.output.cells 1≠Γ.one ∧
      j+1≤H ∧ (pass H ↔ j+1<H) ∧ (¬pass H ↔ j+1=H)

theorem at_clock (s : Supply) (r : Record q A l B) (own : Shore.real A l)
    (P : Pairs p n) (f : Slot (3*u) → Input n) (e : Corner ↪ Slot (3*u))
    (latest : e origin=r.last) (inj : Function.Injective f) (sat : z∈SAT.language) :
    physical s r P f e z := by
  let pass := fun t =>
    SecondExchange.total K15Code.f (Press.sectionCube s P z f (Press.opened r t) false e)=1
  let j := r.clock r.last
  have detect := Press.Shared.detected (s:=s) (P:=P) r false latest inj sat
  obtain ⟨empty,single,_⟩ := Press.times r
  obtain ⟨H,c,path,halt,no,_,bound,late,_⟩ := StopClock.actual r own
  have eq : pass H ↔ j+1<H := (detect H).trans late
  refine ⟨(detect _).mpr empty,fun yes => Finset.singleton_ne_empty _
    (single.symm.trans ((detect _).mp yes)),H,c,path,halt,no,bound,eq,?_⟩
  have endAt : (¬r.clock r.last+1<H) ↔ r.clock r.last+1=H := by omega
  exact (not_congr eq).trans endAt

def decision (A : TM j) (p : Bits) :=
  ∃ (T : ℕ → ℕ) (c : Cfg j A.Q) (t : ℕ),
    A.DecidesInTime Shore.Q T ∧ t≤T p.length ∧
    A.reachesIn t (A.initCfg p) c ∧ A.halted c ∧ c.output.cells 1=Γ.zero

theorem reject (fast : CoastlineQ.Own.fast A) (bad : p∉Shore.Q) : decision A p := by
  obtain ⟨_,T,dec,_⟩ := fast
  obtain ⟨c,t,lim,path,stop,_,neg⟩ := dec p
  exact ⟨T,c,t,dec,lim,path,stop,neg bad⟩

def result (s : Supply) (q : Process m) (l h : ℕ) (B : Port.Board (3*u))
    (r : Record q m.A l B) (P : Pairs (Shore.page m.A l) n)
    (f : Slot (3*u) → Input n) (e : Corner ↪ Slot (3*u)) (R : Bits → Bits) :=
  let p := Shore.page m.A l
  let c := SourcePanel.lastCode q p h
  let z := R (Complexity.pair p c)
  B.page=p ∧ Shore.real m.A l ∧ decision m.A p ∧ p∉Shore.Q ∧
  (∀ k, Trail.log q.writer.fn q.reader.fn p (h+k)=Trail.log q.writer.fn q.reader.fn p h) ∧
  c.length≤p.length^3 ∧ StopCross.all_twist P f e R ∧ Press.twist P z f e ∧
  e origin=r.last ∧ charged s r P f z ∧ physical s r P f e z

set_option maxHeartbeats 1800000 in
theorem actual (s : Supply) (L : ℕ) :
    ∃ (m : Cube.Machines) (q : Process m) (l h u n : ℕ) (B : Port.Board (3*u))
      (r : Record q m.A l B) (P : Pairs (Shore.page m.A l) n)
      (f : Slot (3*u) → Input n) (e : Corner ↪ Slot (3*u)) (R : Bits → Bits),
      L≤u ∧ 0<u ∧ R∈FP ∧ Press.SourceTest R ∧ Function.Injective f ∧
      result s q l h B r P f e R := by
  obtain ⟨R,fp,src,_,_,_,_,_,_,m,q,_,_,_,_,_,_,_,_,_,stages⟩ := Press.price_point s
  obtain ⟨u,hi,big,_,_,_,x,B,y,h,T,r,e,_,aligned,_,P,f,_,_,_,group,_⟩ := stages L
  let p := Shore.page m.A x.val
  let c := SourcePanel.lastCode q p h
  have pos : 0<u := by omega
  have inj := group.1.matching.distinct
  have valid : p∈Shore.dom := PNPBlueprint.FixedAlternation.NativeSafety.uniformCompactDomain_own _ _
  have bad : p∉Shore.Q := Shore.no x.property
  have final := aligned.stage.trail.final
  have late := aligned.stage.entries.2
  have price : c.length ≤ p.length^3 := (final.rows (h-1) (by omega)).2.1.2.1
  obtain ⟨freeze,turn⟩ := SourceStop.frozen_twist final valid P f e src inj
  have all := (StopCross.no_iff P f e src valid inj).mp bad
  have sat := (Press.crossed_iff P (R (Complexity.pair p c)) f e inj).2.mp (turn c price).2
  exact ⟨m,q,x.val,h,u,_,B,r,P,f,e,R,hi,pos,fp,src,inj,aligned.stage.packet,x.property,
    reject m.dec bad,bad,freeze,price,all,(turn c price).2,aligned.latest,
    every_time s r pos P f inj sat,at_clock s r x.property P f e aligned.latest inj sat⟩

end
end FinalWeave.StopJoint
#print axioms FinalWeave.StopJoint.every_time
#print axioms FinalWeave.StopJoint.at_clock
#print axioms FinalWeave.StopJoint.reject
#print axioms FinalWeave.StopJoint.actual
