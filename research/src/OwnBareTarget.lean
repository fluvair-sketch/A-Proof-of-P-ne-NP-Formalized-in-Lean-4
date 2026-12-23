import OwnBarePrefixReturn
import OwnSliceNarrowReal
import OwnNeedleTarget

/-! The true transition supplies a failing row of the masked guard.
    The guard then fixes every field of any failure, even on a raw packet. -/
namespace CoastlineQ.Own.Bare
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next
open Coast.Native (Bits NativeFits viewMeta width clears)
open Quant
open scoped Classical
noncomputable section

variable {j : ℕ} (A : TM j) (pad : ℕ)

structure EndAt (r R : ℕ) (f : Cfg 1 (machine A).toTM.Q) (C : RawCircuit) : Prop where
  path : (machine A).toTM.reachesIn r (Select.packet A pad).cfg f
  live : f.state≠(machine A).toTM.qhalt
  small : Motion.radius (machine A).toTM (Select.packet A pad).cfg r R
  wf : C.WellFormed (width (Select.packet A pad).w)
  exactRead : ∀ i m a v, NativeFits (Select.packet A pad).w i m a →
    (inv (Select.packet A pad) C i m a v=true ↔
      (Motion.test (Physical.model A) (Select.packet A pad).cfg r R).rel i m a v)

variable {R H t : ℕ} {C G : RawCircuit} {z y f : Cfg 1 (machine A).toTM.Q}

private theorem worker (G : RawCircuit) (r : Bits) :
    Shore.rawTest (Shore.page A pad) G.encode r = [true] ↔
      clears (machine A) (Select.packet A pad).w (Select.packet A pad).d
        (Select.packet A pad).cfg (Select.packet A pad).state G r := by
  rw [Shore.worker]
  exact ⟨fun h => (List.cons.inj h).1,fun h => congrArg (fun b => [b]) h⟩

private theorem unmask (e : EndAt A pad H R f C) (clock : H<2^(Select.packet A pad).w)
    (l : t<H) (p : (machine A).toTM.reachesIn (t+1) (Select.packet A pad).cfg y)
    (live : y.state≠(machine A).toTM.qhalt)
    (read : Needle.Reads (Select.packet A pad) C G (t+1)) :
    ∃ D, EndAt A pad (t+1) R y D ∧ Slice.Narrow.Mask (Select.packet A pad) D G t := by
  let P := Select.packet A pad
  obtain ⟨U,ok,_,hits⟩ := Slice.cutoff P.D P.w (t+1) (lt_of_le_of_lt l clock)
  obtain ⟨D,h,_,same⟩ := merge (P:=P) e.wf ok
  have split (i m a v) (fit : NativeFits P.w i m a) :
      inv P D i m a v=true ↔ inv P C i m a v=true ∧ i≤t+1 := by
    rw [same,NativeJoin.meet,Bool.and_eq_true]
    exact and_congr_right fun _ => hits i m a v fit.1
  refine ⟨D,⟨p,live,fun i s => e.small _ (s.trans l),h,?_⟩,?_⟩
  · intro i m a v fit
    rw [split i m a v fit,e.exactRead _ _ _ _ fit]
    simp only [Coast.Native.Frame.rel,Motion.test]
    exact ⟨fun u => ⟨⟨u.2,u.1.1.2⟩,u.1.2⟩,fun u => ⟨⟨⟨u.1.1.trans l,u.1.2⟩,u.2⟩,u.1.1⟩⟩
  intro i m a v fit
  rw [read i m a v fit,split i m a v fit,and_assoc]

private theorem failure_at (e : EndAt A pad (t+1) R y C)
    (mask : Slice.Narrow.Mask (Select.packet A pad) C G t)
    (pre : (machine A).toTM.reachesIn t (Select.packet A pad).cfg z)
    (det : ∀ m, Motion.same (Physical.model A) m (viewMeta z) → m=viewMeta z)
    {s : Bits} (bad : Shore.rawTest (Shore.page A pad) G.encode s ≠ [true]) :
    Slice.At (Select.packet A pad) t z y s := by
  let P := Select.packet A pad
  obtain ⟨B,base,limit⟩ := Select.space A pad
  have hit := Slice.Narrow.from_guard (P:=P) (C:=C) (G:=G) (t:=t) (R:=R) (f:=y)
    (r:=s) (F:=Physical.model A) (B:=B) (Physical.correct A) e.path e.live e.small
    base limit e.exactRead mask (mt (worker A pad G s).mpr bad)
  dsimp only at hit
  rw [show Motion.frame P.D.toTM P.cfg t=z from Elevator.Third.sim _ pre] at hit
  obtain ⟨m,w,dec,_,color,u,o,old⟩ := hit
  have eq : w=Slice.fields z y := by
    funext i
    cases i with
    | inl i => exact old i
    | inr i => cases i;exact u;exact o
  rw [det _ color,eq] at dec
  exact dec

theorem target_exact (e : EndAt A pad H R f C) (clock : H≤(Select.packet A pad).d)
    (l : t<H) (pre : (machine A).toTM.reachesIn t (Select.packet A pad).cfg z)
    (det : ∀ m, Motion.same (Physical.model A) m (viewMeta z) → m=viewMeta z)
    (read : Needle.Reads (Select.packet A pad) C G (t+1)) :
    ∃ r : Bits, r.length=Shore.width (Shore.page A pad) ∧
      (∀ s, Shore.rawTest (Shore.page A pad) G.encode s≠[true] ↔ s=r) ∧
      Slice.Decoded (Select.packet A pad) t r ∧
      ∃ y, (machine A).toTM.step z=some y ∧ Slice.At (Select.packet A pad) t z y r := by
  let P := Select.packet A pad
  obtain ⟨v,p,endRun⟩ := TM.reachesIn_prefix_internal e.path (show t+1≤H from l)
  have live : v.state≠(machine A).toTM.qhalt := by
    intro h
    have u := (machine A).toTM.reachesIn_le_halt endRun .zero h
    rw [Nat.eq_zero_of_le_zero u] at endRun
    exact e.live (TM.reachesIn_zero_iff.mp endRun ▸ h)
  obtain ⟨a,path,tail⟩ := TM.reachesIn_split_internal (a:=t) (b:=1) p
  have eq := TM.reachesIn_right_unique pre path
  subst a
  obtain ⟨b,m,last⟩ := TM.reachesIn_succ_iff.mp tail
  have step : (machine A).toTM.step z=some v := by rwa [←TM.reachesIn_zero_iff.mp last]
  obtain ⟨B,base,limit⟩ := Select.space A pad
  have top : H<2^P.w := clock.trans_lt ((Nat.le_add_left _ B).trans_lt limit)
  obtain ⟨D,ready,mask⟩ := unmask A pad e top l p live read
  obtain ⟨r,size,actual,bad⟩ := Slice.masked_failure (P:=P) (C:=D) (G:=G)
    (F:=Physical.model A) (R:=R) (Select.codec A pad) ⟨B,base,limit⟩
    pre step (l.trans_le clock) ready.exactRead mask
  have row : Slice.At P t z v r := actual
  refine ⟨r,?_,?_,⟨viewMeta z,Slice.heads (viewMeta v),Slice.fields z v,row⟩,v,step,row⟩
  · rw [Shore.packet_length]
    exact size
  · intro s
    constructor
    · intro fail
      have other := failure_at A pad ready mask pre det fail
      exact Slice.Code.inject (state:=P.state) (Slice.Code.native (D:=machine A)) other row
    · rintro rfl
      exact mt (worker A pad G _).mp bad

theorem target (e : EndAt A pad H R f C) (clock : H≤(Select.packet A pad).d)
    (l : t<H) (pre : (machine A).toTM.reachesIn t (Select.packet A pad).cfg z)
    (det : ∀ m, Motion.same (Physical.model A) m (viewMeta z) → m=viewMeta z)
    (read : Needle.Reads (Select.packet A pad) C G (t+1)) :
    ∃ r : Bits, r.length=Shore.width (Shore.page A pad) ∧
      (∀ s, Shore.rawTest (Shore.page A pad) G.encode s≠[true] ↔ s=r) ∧
      Slice.Decoded (Select.packet A pad) t r := by
  obtain ⟨r,size,only,decoded,_⟩ := target_exact A pad e clock l pre det read
  exact ⟨r,size,only,decoded⟩

end
end CoastlineQ.Own.Bare
#print axioms CoastlineQ.Own.Bare.target_exact
#print axioms CoastlineQ.Own.Bare.target
