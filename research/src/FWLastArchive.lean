import FWLastMixed

/-! Specialize to the actual selected archive. At every scale the last
    generated row lies strictly after the recorded physical origin.
    There is ONE fixed layout and one reference run for all candidates. -/
namespace FinalWeave.LastStep
open Complexity KnotRoundTrip.Next Coast.Native
open CoastlineQ.Own CoastlineQ.Own.Cube.OriginCut
open CoastlineQ.Own.Cube (Fault forcedSet)
open CoastlineQ.Own.Cube.Bundle (Trail)
open CoastlineQ.Own.Cube.Bundle.Trail (answer failure log)
open Feedback.Native (agrees demand)
open PNP.Weaving (Supply)
open PNP.Replay (Slot Run)
open Pairs (Input)
open _root_.Weave.OddCube (Corner origin)
open scoped Classical
noncomputable section
variable {t n u j l : ℕ} {F H R : Bits → Bits} {p : Bits} {T : Finset Bits}

def selected (p : Bits) (t : ℕ) (F H : Bits → Bits) (T : Finset Bits)
    (u : ℕ) (e : Corner ↪ Slot (3*u)) (i : ℕ) :=
  Trail.Final F H p (t+1) T ∧
  2^(3*u)+1 ≤ (forcedSet p).card ∧ (forcedSet p).card ≤ t ∧
  i < (forcedSet p).card ∧
  Fault p (answer F H p i) (failure F H p i) ∧
  failure F H p t ∉ forcedSet p ∧
  ∃ h : Slot (3*u) → ℕ, h (e origin)=i ∧ ∀ k,
    h k < (forcedSet p).card ∧ Fault p (answer F H p (h k)) (failure F H p (h k))

set_option maxHeartbeats 1600000 in
theorem actual (s : Supply) (L : ℕ) :
    ∃ (j : ℕ) (A : TM j) (l t u n : ℕ) (F H R : Bits → Bits)
      (T : Finset Bits) (P : Pairs (Shore.page A l) n) (f : Slot (3*u) → Input n)
      (e : Corner ↪ Slot (3*u)) (i : ℕ),
      Shore.real A l ∧ L≤u ∧ 0<u ∧ F∈FP ∧ H∈FP ∧ R∈FP ∧
      Press.SourceTest R ∧ Function.Injective f ∧
      selected (Shore.page A l) t F H T u e i := by
  obtain ⟨R,fp,source,_,_,_,_,_,_,m,q,_,_,_,_,_,_,_,_,_,stages⟩ := Press.price_point s
  obtain ⟨u,high,large,_,_,_,x,b,y,h,T,r,e,d,align,_,P,f,_,_,_,group,_⟩ := stages L
  let p := Shore.page m.A x.val
  have size := align.stage.entries
  rw [align.stage.packet] at size
  have out := align.stage.trail
  have early (k) : Fault p (answer q.writer.fn q.reader.fn p (r.atRound k))
      (failure q.writer.fn q.reader.fn p (r.atRound k)) := by
    rw [show answer q.writer.fn q.reader.fn p (r.atRound k)=(r.code k).encode from r.current k,
      show failure q.writer.fn q.reader.fn p (r.atRound k)=b.row k from r.row k]
    exact r.correct k
  have writer : q.writer.fn∈FP := ⟨q.writer.power,q.writer.k,q.writer.M,q.writer.time,
    q.writer.run,q.writer.poly⟩
  have reader : q.reader.fn∈FP := ⟨q.reader.power,q.reader.k,q.reader.M,q.reader.time,
    q.reader.run,q.reader.poly⟩
  have hi : h-1<h := by omega
  have endAt : Trail.Final q.writer.fn q.reader.fn p (h-1+1) T := by
    rw [Nat.sub_add_cancel (by omega : 1≤h)]
    exact out.final
  exact ⟨_,m.A,x.val,h-1,u,_,q.writer.fn,q.reader.fn,R,T,P,f,e,r.atRound r.last,
    x.property,high,by omega,writer,reader,fp,source,group.1.matching.distinct,
    endAt,size.1,Nat.le_sub_one_of_lt size.2,r.before _,early _,
    mt (out.phase _ hi).1.mp (by omega),r.atRound,congrArg r.atRound align.latest,
    fun k => ⟨r.before _,early k⟩⟩

def account (s : Supply) (P : Pairs p n) (f : Slot (3*u) → Input n)
    (e : Corner ↪ Slot (3*u)) (R : Bits → Bits) (c : Bits) :=
  Press.replay s P (R (Complexity.pair p c)) f {e origin} false

theorem all_codes (a : Trail.Final F H p (t+1) T)
    (s : Supply) (P : Pairs p n) (f : Slot (3*u) → Input n) (e : Corner ↪ Slot (3*u))
    (src : Press.SourceTest R) (valid : p∈Shore.dom) (inj : Function.Injective f) (pos : 0<u) :
    ∃ w : PNP.ArithmeticTransfer.Joint s u,
      (∀ q, w.precise q ∧ w.charge q=q*2^(3*u) ∧
        w.first.price q=q ∧ w.second.price q=q*(2^(3*u)-1)) ∧
      ∀ c : Bits, c.length≤p.length^3 →
        Press.twist P (R (Complexity.pair p c)) f e ∧
        w.run=account s P f e R c := by
  have miss (c : Bits) (short : c.length≤p.length^3) : ¬Crossing.Full p c := by
    obtain ⟨k,lt,bad⟩ := Borrow.last_row a short
    exact fun full => bad (full.2 _ (a.core.typed _ (a.rows k lt).2.1.1))
  have sat := (Press.source_iff src valid).mpr (miss [] (Nat.zero_le _))
  obtain ⟨w,_,fees,all⟩ := common_price s P f inj pos e src valid sat {e origin} false
  refine ⟨w,fun q => ?_,fun c fee => all c (miss c fee)⟩
  obtain ⟨ok,total,left,right⟩ := fees q
  rw [Finset.card_compl,Fintype.card_fin,Finset.card_singleton] at right
  exact ⟨ok,total,by simpa using left,right⟩

/-- Supply implies collapse in this archive. Hence an all-input exact
    gate, if invoked here, is conditional on the very same premise. -/
theorem global_gate (s : Supply) :
    ∃ g∈FP, (∀ x, BarrierRoundTrip.Thread.Built x (g x)) ∧
      ∃ d, Three.ExactGate g d := by
  obtain ⟨g,fp,built⟩ := BarrierRoundTrip.Thread.build
  exact ⟨g,fp,built,(BarrierRoundTrip.Plain.precise_iff fp built).mpr
    (CoastlineQ.Own.Source.supply ⟨s⟩)⟩

end
end FinalWeave.LastStep
#print axioms FinalWeave.LastStep.actual
#print axioms FinalWeave.LastStep.all_codes
#print axioms FinalWeave.LastStep.global_gate
