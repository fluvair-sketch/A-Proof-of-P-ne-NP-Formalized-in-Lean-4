import FWLoopCuts

/-! A single source for the old three outcomes, fixed-point extension,
    the half-open invoice and all native responses. No all-cuts
    decoding assumption occurs in the gate challenge. -/
namespace FinalWeave.Loop
open Complexity KnotRoundTrip.Next Coast.Native
open CoastlineQ.Own CoastlineQ.Own.Cube.OriginCut
open CoastlineQ.Own.Cube.Bundle (Trail Process Record)
open CoastlineQ.Own.Cube.Bundle.Trail (failure log)
open Feedback.Native (demand agrees)
open Pairs (Input)
open PNP.Replay (Slot Book Accurate Run)
open PNP.Weaving (Supply)
open PNP.ArithmeticTransfer (Joint)
open Paid (Vec signal)
open WeftOutside (outside fits fork common)
open scoped Classical
noncomputable section
variable {p z c : Bits} {F H R : Bits → Bits} {t E n q : ℕ} {T D : Finset Bits} {A : List Bits}

open BarrierRoundTrip
open _root_.Weave.OddCube (Corner origin)
open _root_.CoastlineQ.Own.Cube.Observation (visible)
variable {m : Cube.Machines} {pr : Process m} {u l : ℕ} {G g : Bits → Bits}
    {B : Port.Board (3*u)} {d : Three.Gate}

def testcase (A : TM n) (l E : ℕ) {k : ℕ} (P : Pairs (Shore.page A l) k)
    (R : Bits → Bits) (src : Press.SourceTest R) (f : Slot E → Input k)
    (inj : Function.Injective f) (c : Bits) (fee : c.length≤(Shore.page A l).length^3) :
    Three.Test := ⟨n,A,l,k,P,E,R,c,f,inj,src,fee⟩

def returnAt (s : Supply) (G g : Bits → Bits) (d : Three.Gate)
    (r : Record pr m.A l B) (h : ℕ) (T : Finset Bits)
    (e : Corner ↪ Slot (3*u)) (P : Pairs (Shore.page m.A l) n)
    (f : Slot (3*u) → Input n) (R : Bits → Bits) :=
  let p := Shore.page m.A l
  let seed := SourcePanel.lastCode pr p h
  let v := G (Complexity.pair p seed)
  let past := (log pr.writer.fn pr.reader.fn p (h-1)).tests
  let last := failure pr.writer.fn pr.reader.fn p (h-1)
  let z := R (Complexity.pair p seed)
  let new := R (Complexity.pair p v)
  LoopMax.preserves p seed v ∧ G (Complexity.pair p v)=v ∧ frozen p v past T last ∧
  Press.twist P new f e ∧
  ∃ (src : Press.SourceTest R) (inj : Function.Injective f) (fee : v.length≤p.length^3)
    (a : Weft.Panel s m P z (3*u)) (τ : ℕ) (w : Joint s u),
    let U := Press.opened r τ
    let t := testcase m.A l (3*u) P R src f inj v fee
    Press.opened r (r.clock r.last+1)={r.last} ∧ ({r.last} : Finset _) ⊂ U ∧
    U.card=2^(3*u)/2 ∧ w.run=Press.replay s P z f U false ∧
    w.run=Press.replay s P new f U false ∧ StopCross.meets w U ∧
    (∀ k, let V := Press.opened r k
      1<V.card → V.card<2^(3*u) → V≠U →
      ∃ i∈V, ∃ j∉V, let x := Mask.pin i+Mask.pin j
        triggered t d w.toBook r.last x 0 i ∧ StopParity.part U x=StopParity.part U 0 ∧
        StopParity.part V x≠StopParity.part V 0) ∧
    (affordable s r w.run p past T ↔ need (3*u)≤(peaks p past T).card) ∧
    (∀ x y i, silentAt w.toBook r.last x y i →
      Weft.Contrast s m P z (visible B e) T (a.code x) (a.code y) (a.site i) ∧
      Weft.probeBit a r.last x=Weft.probeBit a r.last y ∧
      Weft.probeBit a i x≠Weft.probeBit a i y ∧
      (∃ τ, StopParity.part (Press.opened r τ) x≠StopParity.part (Press.opened r τ) y)) ∧
    (∀ i x, let j := Mask.enumeration (3*u)
      Mask.value j d (j.symm i) (j.symm r.last) x=
        Mask.bit (Weft.probeBit a i x)+Mask.bit (Weft.probeBit a r.last x)) ∧
    (∀ k, ¬t.Result g d w.toBook k) ∧ remaining t d w.toBook r.last ∧
    ¬Three.available m.A l

set_option maxHeartbeats 2600000 in
theorem link (s : Supply) (law : liftSpec G)
    (built : ∀ v, Thread.Built v (g v)) (gate : Three.ExactGate g d)
    (r : Record pr m.A l B) (pos : 0<u) (h K : ℕ) (kp : 0<K)
    (T : Finset Bits) (e : Corner ↪ Slot (3*u)) (P : Pairs (Shore.page m.A l) n)
    (f : Slot (3*u) → Input n) (inj : Function.Injective f) (src : Press.SourceTest R)
    (own : Shore.real m.A l) (agree : Agreement m (Shore.page m.A l) T (visible B e) K P)
    (out : Cube.Bundle.Output m pr (Shore.page m.A l) h T)
    (late : (Cube.forcedSet (Shore.page m.A l)).card<h)
    (big : 400*K≤(Shore.page m.A l).length)
    (size : 2^(3*u) ≤ (Shore.page m.A l).length^3)
    {J : List (List ℕ)}
    (legal : ∀ u v, PNP.TriangleSimulation.signature s.reader.level (Complexity.pair u v)∈J)
    (letters : J.toFinset.card≤(Shore.page m.A l).length) :
    returnAt s G g d r h T e P f R := by
  let p := Shore.page m.A l
  let seed := SourcePanel.lastCode pr p h
  let v := G (Complexity.pair p seed)
  let z := R (Complexity.pair p seed)
  let new := R (Complexity.pair p v)
  have negative : p∉Shore.Q := Shore.no own
  have valid : p∈Shore.dom := PNPBlueprint.FixedAlternation.NativeSafety.uniformCompactDomain_own _ _
  have hi : h-1<h := by omega
  have final : Trail.Final pr.writer.fn pr.reader.fn p (h-1+1) T := by
    rw [Nat.sub_add_cancel (by omega : 1≤h)]
    exact out.final
  obtain ⟨inc,stay,endpt⟩ := freeze law final (mt (out.phase _ hi).1.mp (by omega))
  have short : seed.length≤p.length^3 := (out.final.rows (h-1) hi).2.1.2.1
  have fee : v.length≤p.length^3 := endpt.1.1
  have all := (StopCross.no_iff P f e src valid inj).mp negative
  have sat : z∈SAT.language := (Press.crossed_iff P _ f e inj).2.mp (all seed short)
  have sat' : new∈SAT.language := (Press.crossed_iff P _ f e inj).2.mp (all v fee)
  obtain ⟨a,_⟩ := Weft.prepare s m out.final.core P agree.scale z kp big size legal letters
    (fun _ => ())
  have allTimes := StopJoint.every_time s r pos P f inj sat
  obtain ⟨τ,single,sub,halfway,_,_⟩ := StopJoint.first_and_half r pos allTimes
  rw [single] at sub
  let U := Press.opened r τ
  let play := Press.replay s P z f U false
  let w := Allocate.allocate s play Uᶜ
  have wr : w.run=Press.replay s P z f U false := rfl
  have bill : StopCross.meets w U := StopCross.one_cut s play pos U
  let t := testcase m.A l (3*u) P R src f inj v fee
  have miss (k) : ¬t.Result g d w.toBook k := by
    rintro (⟨x,hole⟩|cost|yes)
    · exact (gate.2 _).2.not_ge hole
    · exact cost.ne (bill.1 k).2.2.2.symm
    exact negative yes
  refine ⟨inc,stay,endpt,all v fee,src,inj,fee,a,τ,w,single,sub,halfway,wr,
    wr.trans (LastStep.same_run s P f inj sat sat' U false false),bill,
    ?_,Loop.exact r w.run s pos U halfway,?_,?_,miss,?_,fun h => negative (Three.to_code h)⟩
  · intro k V many proper ne
    have key : r.last∈U := sub.1 (Finset.mem_singleton_self _)
    obtain ⟨i,vi,j,vj,test,eq,diff⟩ := every_other r τ rfl key w bill play rfl k
      (show V=Press.opened r k from rfl) many proper ne
    exact ⟨i,vi,j,vj,resume t built (fun b => (gate.2 b).1)
      (fun b => (gate.2 _).2) negative test,eq,diff⟩
  · intro x y i test
    have ne := test.2.2.1
    have same : Weft.probeBit a r.last x=Weft.probeBit a r.last y := by
      apply (by decide : ∀ b c : Bool, Mask.bit b=Mask.bit c → b=c)
      exact (a.probe x _).trans (test.2.1.trans (a.probe y _).symm)
    exact ⟨a.contrast valid negative out.final.core agree sat ne,same,
      fun eq => ne ((a.probe x i).symm.trans ((congrArg Mask.bit eq).trans (a.probe y i))),
      LoopClock.change r x y (fun eq => ne (congrFun eq i))⟩
  · exact fun i x => query a built (fun b => (gate.2 b).1)
      (fun b => (gate.2 _).2) r.last i x
  exact residual t built (fun b => (gate.2 b).1) (show 3≤3*u by omega)
    w.toBook (q:=4*(3*u)) le_rfl (bill.1 _).1 r.last (miss _)

set_option maxHeartbeats 1900000 in
theorem actual (s : Supply) :
    ∃ (G g : Bits → Bits) (d : Three.Gate) (m : Cube.Machines)
      (pr : Process m) (R : Bits → Bits),
      G∈FP ∧ liftSpec G ∧ g∈FP ∧ (∀ x, Thread.Built x (g x)) ∧ Three.ExactGate g d ∧
      R∈FP ∧ Press.SourceTest R ∧
      ∀ L, ∃ (u l n h : ℕ) (B : Port.Board (3*u)) (r : Record pr m.A l B)
        (T : Finset Bits) (e : Corner ↪ Slot (3*u)) (P : Pairs (Shore.page m.A l) n)
        (f : Slot (3*u) → Input n),
        L≤u ∧ 0<u ∧ B.page=Shore.page m.A l ∧ Shore.real m.A l ∧
        e origin=r.last ∧ Cube.Bundle.Output m pr (Shore.page m.A l) h T ∧
        returnAt s G g d r h T e P f R := by
  obtain ⟨G,fast,law⟩ := upgrade (CoastlineQ.Own.Source.supply ⟨s⟩)
  obtain ⟨g,fp,built,d,gate⟩ := LastStep.global_gate s
  obtain ⟨J,legal⟩ := s.finite
  obtain ⟨R,rfp,src,_,_,_,_,_,_,m,pr,_,_,K,_,_,_,_,kp,_,stages⟩ := Press.price_point s
  refine ⟨G,g,d,m,pr,R,fast,law,fp,built,gate,rfp,src,fun L => ?_⟩
  obtain ⟨u,high,big,_,_,_,x,B,y,h,T,r,e,_,stage,_,P,f,_,agree,_,group,_⟩ :=
    stages (max L (max J.toFinset.card (400*K)))
  have wide : 2^u≤(Shore.page m.A x.val).length := by
    rw [←stage.stage.packet,stage.stage.data.size]
    exact Nat.le_mul_of_pos_left _ m.pos
  have rise := Nat.lt_two_pow_self.le.trans wide
  have size : 2^(3*u)≤(Shore.page m.A x.val).length^3 := by
    rw [Nat.mul_comm 3,pow_mul]
    exact Nat.pow_le_pow_left wide _
  have late := stage.stage.entries.2
  rw [stage.stage.packet] at late
  exact ⟨u,x.val,_,h,B,r,T,e,P,f,(max_le_iff.mp high).1,by omega,stage.stage.packet,
    x.property,stage.latest,stage.stage.trail,link s law built gate r (by omega) h K kp T e P f
      group.1.matching.distinct src x.property agree stage.stage.trail late (by omega)
      size legal (by omega)⟩
end
end FinalWeave.Loop
#print axioms FinalWeave.Loop.link
#print axioms FinalWeave.Loop.actual
