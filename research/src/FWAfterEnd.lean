import FWAfterPolicy

/-! One real archive, one fixed side per invoice, the counter-move
    chosen after a substitution. Give an actual nonvacuous substitution
    at each marked slot using the literal archived word. -/
namespace FinalWeave.After
open Complexity KnotRoundTrip.Next Coast.Native
open CoastlineQ.Own CoastlineQ.Own.Cube.OriginCut
open CoastlineQ.Own.Cube.Bundle (Trail Process Record Alone)
open CoastlineQ.Own.Cube.Bundle.Trail (failure log)
open Feedback.Native (demand agrees)
open Pairs (Input)
open PNP.Replay (Slot Book Accurate Run)
open PNP.Weaving (Supply)
open PNP.ArithmeticTransfer (Joint)
open Paid (Vec signal)
open AfterImprove (shared best)
open scoped Classical
noncomputable section
variable {p c v r j e d z : Bits} {F H R : Bits → Bits} {t E n q : ℕ}
    {T D : Finset Bits} {A : List Bits}

open BarrierRoundTrip
open LoopMax (preserves)
open _root_.Weave.OddCube (Corner origin)
open _root_.CoastlineQ.Own.Cube.Observation (visible)
variable {G J B g : Bits → Bits} {gate : Three.Gate} {m : Cube.Machines} {pr : Process m}
    {u l h : ℕ} {board : Port.Board (3*u)} {s : Supply}

def actualSlots (rec : Record pr m.A l board)
    (G : Bits → Bits) (gate : Three.Gate) (c z : Bits)
    (w : Book (3*u)) (U : Finset (Slot (3*u))) :=
  let p := Shore.page m.A l
  ∀ i, let j := board.row i
       let e := (rec.code i).encode
       Turn p c e z e j ∧ G (Complexity.pair p e)=e ∧
       (∀ d r, move p c d r → lost p c d j →
         preserves p d e ∧ Turn p c d r e j ∧ ∀ k, lost p c e k ↔ k=j) ∧
       (i≠rec.last → ∃ k, k≠i ∧ k≠rec.last ∧
         let x := Mask.pin i + Mask.pin k
         Loop.silentAt w rec.last x 0 i ∧ Loop.marked gate rec.last i x 0 ∧
         StopParity.part U x=StopParity.part U 0)

def situation (s : Supply) (G J B g : Bits → Bits) (gate : Three.Gate)
    (rec : Record pr m.A l board) (h : ℕ) (T : Finset Bits)
    (e : Corner ↪ Slot (3*u)) (P : Pairs (Shore.page m.A l) n)
    (f : Slot (3*u) → Input n) (R : Bits → Bits) :=
  let p := Shore.page m.A l
  let c := G (Complexity.pair p (SourcePanel.lastCode pr p h))
  let last := failure pr.writer.fn pr.reader.fn p (h-1)
  let past := (log pr.writer.fn pr.reader.fn p (h-1)).tests
  Loop.frozen p c past T last ∧
  ∃ (src : Press.SourceTest R) (inj : Function.Injective f) (fee : c.length≤p.length^3) (τ : ℕ),
    let tst := Loop.testcase m.A l (3*u) P R src f inj c fee
    let U := Press.opened rec τ
    let run := Press.replay s P (R (Complexity.pair p c)) f U false
    let w := Allocate.allocate s run Uᶜ
    rec.last∈U ∧ U.card=2^(3*u)/2 ∧ StopCross.meets w U ∧
    (∀ y : Bits, y.length≤p.length^3 →
      Press.twist P (R (Complexity.pair p y)) f e ∧
      run=Press.replay s P (R (Complexity.pair p y)) f U false) ∧
    (∀ (W : Joint s u), W.run=run → ∀ k, 4*(3*u)≤k → W.precise k →
      W.charge k≤k*2^(3*u) →
        response tst G J B gate W.toBook rec.last U ∧ ¬tst.Result g gate W.toBook k) ∧
    actualSlots rec G gate c last w.toBook U ∧
    (∀ i, i≠rec.last → ∃ k, k≠i ∧ k≠rec.last ∧
       Loop.triggered tst gate w.toBook rec.last (Mask.pin i+Mask.pin k) 0 i) ∧
    ¬Three.available m.A l

set_option maxHeartbeats 2300000 in
theorem join (law : Loop.liftSpec G) (find : Find J) (improve : Improve B)
    (built : ∀ x, Thread.Built x (g x)) (cheap : Three.ExactGate g gate)
    (rec : Record pr m.A l board) (pos : 0<u) (real : Shore.real m.A l)
    (space : 2*((2^(3*u)+1)^(Shore.width (Shore.page m.A l))) < 2^(2^(3*u)/2-3))
    (out : Cube.Bundle.Output m pr (Shore.page m.A l) h T)
    (late : (Cube.forcedSet (Shore.page m.A l)).card<h)
    (e : Corner ↪ Slot (3*u)) (P : Pairs (Shore.page m.A l) n)
    (f : Slot (3*u) → Input n) (inj : Function.Injective f) (src : Press.SourceTest R) :
    situation s G J B g gate rec h T e P f R := by
  let p := Shore.page m.A l
  let c := G (Complexity.pair p (SourcePanel.lastCode pr p h))
  let last := failure pr.writer.fn pr.reader.fn p (h-1)
  have no : p∉Shore.Q := Shore.no real
  have valid : p∈Shore.dom := PNPBlueprint.FixedAlternation.NativeSafety.uniformCompactDomain_own _ _
  have endAt : h-1<h := by omega
  have a : Trail.Final pr.writer.fn pr.reader.fn p (h-1+1) T := by
    rw [Nat.sub_add_cancel (by omega : 1≤h)]
    exact out.final
  have free : last∉Cube.forcedSet p := mt (out.phase _ endAt).1.mp (by omega)
  obtain ⟨_,_,frozen⟩ := Loop.freeze law a free
  have top : LastStep.maximal p c := frozen.1
  have all := (StopCross.no_iff P f e src valid inj).mp no
  have sat (v : Bits) (small : v.length≤p.length^3) :
      R (Complexity.pair p v)∈SAT.language := (Press.crossed_iff P _ f e inj).2.mp (all v small)
  let z := R (Complexity.pair p c)
  have live : z∈SAT.language := sat c top.1
  obtain ⟨τ,single,sub,middle,_⟩ := StopJoint.first_and_half rec pos
    (StopJoint.every_time s rec pos P f inj live)
  rw [single] at sub
  let U := Press.opened rec τ
  have key : rec.last∈U := sub.1 (Finset.mem_singleton_self _)
  let run := Press.replay s P z f U false
  let w := Allocate.allocate s run Uᶜ
  let tst := Loop.testcase m.A l (3*u) P R src f inj c top.1
  have special (i : Slot (3*u)) (ne : i≠rec.last) :
      ∃ k, k≠i ∧ k≠rec.last ∧
        Loop.triggered tst gate w.toBook rec.last (Mask.pin i+Mask.pin k) 0 i ∧
        StopParity.part U (Mask.pin i+Mask.pin k)=StopParity.part U 0 := by
    obtain ⟨k,ki,ka,test,par⟩ := at_slot s run pos middle key ne
    exact ⟨k,ki,ka,Loop.resume tst built (fun _ => (cheap.2 _).1) (fun _ => (cheap.2 _).2)
      no test,par⟩
  refine ⟨frozen,src,inj,top.1,τ,key,middle,StopCross.one_cut s run pos U,
    fun y size => ⟨all y size,LastStep.same_run s P f inj live (sat y size) U false false⟩,
    ?_,?_,?_,fun h => no (Three.to_code h)⟩
  · intro W _ k bits ok low
    refine ⟨ready tst law find improve built cheap top no W.toBook rec.last U
      (show 0<3*u by omega) bits ok low space,?_⟩
    rintro (⟨x,hole⟩|cost|yes)
    · exact (cheap.2 _).2.not_ge hole
    · exact low.not_gt cost
    exact no yes
  · unfold actualSlots
    intro page i j word
    have fault : Cube.Fault p word j := rec.correct i
    have must : j∈Cube.forcedSet p := Cube.member.mpr (Cube.compulsory fault)
    have old : demand p c j := QuantNames.passes a free frozen.2.1 must
    have loss : lost p c word j := ⟨fault.2.1,old,(fault.2.2 _ fault.2.1).mpr rfl⟩
    have on : demand p word last :=
      (fault.pass valid last).mpr (fun eq => free (eq.symm ▸ must))
    have step : move p c word last :=
      ⟨fault.1,a.core.typed _ (a.rows _ (Nat.lt_succ_self _)).2.1.1,on,frozen.2.2.1⟩
    have first := (exact_loss valid no top step loss fault).2.1
    refine ⟨first,(law p word fault.1).2.2.2 first.maximal,
      fun _ _ h k => exact_loss valid no top h k fault,?_⟩
    intro ne
    obtain ⟨k,l,h,bad,par⟩ := special i ne
    exact ⟨k,l,h,bad.1,bad.2.1,par⟩
  intro i ne
  obtain ⟨k,l,h,bad,_⟩ := special i ne
  exact ⟨k,l,h,bad⟩

set_option maxHeartbeats 1700000 in
theorem actual (s : Supply) :
    ∃ (G J B W g : Bits → Bits) (gate : Three.Gate) (m : Cube.Machines)
      (pr : Process m) (R : Bits → Bits),
      G∈FP ∧ Loop.liftSpec G ∧ J∈FP ∧ Find J ∧ B∈FP ∧ Improve B ∧ W∈FP ∧ compact W ∧
      g∈FP ∧ (∀ x, Thread.Built x (g x)) ∧ Three.ExactGate g gate ∧
      R∈FP ∧ Press.SourceTest R ∧
      ∀ L, ∃ (u l n h : ℕ) (board : Port.Board (3*u)) (rec : Record pr m.A l board)
        (T : Finset Bits) (e : Corner ↪ Slot (3*u)) (P : Pairs (Shore.page m.A l) n)
        (f : Slot (3*u) → Input n),
        L≤u ∧ 0<u ∧ board.page=Shore.page m.A l ∧ Shore.real m.A l ∧
        e origin=rec.last ∧ Cube.Bundle.Output m pr (Shore.page m.A l) h T ∧
        situation s G J B g gate rec h T e P f R := by
  have collapse := CoastlineQ.Own.Source.supply ⟨s⟩
  obtain ⟨G,fpG,law⟩ := Loop.upgrade collapse
  obtain ⟨J,B,fpJ,fpB,find,improve⟩ := programs collapse
  obtain ⟨W,fpW,compactW⟩ := refute collapse
  obtain ⟨g,fp,built,gate,cheap⟩ := LastStep.global_gate s
  obtain ⟨R,rfp,src,_,_,_,_,_,_,m,pr,_,_,_,_,_,_,_,_,_,stages⟩ := Press.price_point s
  refine ⟨G,J,B,W,g,gate,m,pr,R,fpG,law,fpJ,find,fpB,improve,fpW,compactW,
    fp,built,cheap,rfp,src,fun L => ?_⟩
  obtain ⟨u,high,big,_,_,_,x,board,y,h,T,rec,e,_,stage,_,P,f,_,_,_,group,_⟩ :=
    stages (max L (100*m.J))
  have late := stage.stage.entries.2
  have room := AfterScale.room board m.pos (max_le_iff.mp high).2 stage.stage.data.size
  rw [stage.stage.packet] at late room
  exact ⟨u,x.val,_,h,board,rec,T,e,P,f,(max_le_iff.mp high).1,by omega,stage.stage.packet,
    x.property,stage.latest,stage.stage.trail,
    join law find improve built cheap rec (by omega) x.property room stage.stage.trail late
      e P f group.1.matching.distinct src⟩
end
end FinalWeave.After
#print axioms FinalWeave.After.join
#print axioms FinalWeave.After.actual
