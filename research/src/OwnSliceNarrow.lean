import OwnSliceNarrowEdge
import OwnSlicePrice

/-! For the masked slice, the failure at clock t always uses one
and the same ordered pair: the two physical heads at time t+1.
All four old values of the decoded trial are then determined. -/
namespace CoastlineQ.Own.Slice
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next.Coast.Native
open Quant Motion
open NativeJoin (prior Old)
open scoped Classical
noncomputable section

variable {P : Packet} {C G : RawCircuit} {t R B : ℕ} {r : Bits}
    {F : Motion.Model P.D.toTM} {f : Cfg 1 P.D.toTM.Q}

namespace Narrow

theorem endpoint {a : Addr} {m : Meta P.D.toTM.Q} {v : Ink}
    (path : P.D.toTM.reachesIn (t+1) P.cfg f)
    (act : ∀ i q b w, NativeFits P.w i q b →
      (inv P C i q b w=true ↔ (test F P.cfg (t+1) R).rel i q b w))
    (clock : t+1<2^P.w) (loc : ∀ i, addressAtMost (2^P.w-1) (a i))
    (hit : inv P C (t+1) m a v=true) (cut : a=Slice.heads (Stop.project P.w m)) :
    a=Slice.heads (viewMeta f) := by
  have eq := (Slice.projected act clock loc hit).2
  rw [Motion.ctrl,show frame P.D.toTM P.cfg (t+1)=f from Elevator.Third.sim _ path] at eq
  rw [cut,Slice.heads,Slice.heads,eq.2.2.1,eq.2.2.2]

theorem all_old {m : Meta P.D.toTM.Q} {v : Old}
    (path : P.D.toTM.reachesIn (t+1) P.cfg f)
    (small : radius P.D.toTM P.cfg (t+1) R)
    (act : ∀ i q b w, NativeFits P.w i q b →
      (inv P C i q b w=true ↔ (test F P.cfg (t+1) R).rel i q b w))
    (dec : decodeTrialBits (k:=2) P.w P.state r=some (.closure t m (Slice.heads (viewMeta f)) v))
    (on : Staged.active P t m (Slice.heads (viewMeta f)) v)
    (ok : prior (inv P C) t m (Slice.heads (viewMeta f)) v=true) :
    let z := frame P.D.toTM P.cfg t
    Motion.same F m (viewMeta z) ∧ v (.inr false)=(z.work 0).read ∧
      v (.inr true)=z.output.read ∧ ∀ i, v (.inl i)=viewCell z (Slice.heads (viewMeta f) i) := by
  obtain ⟨target,head⟩ := Early.oldFits dec
  have old := (act _ _ _ _ target).mp (NativeJoin.prior_at ok Sum.inl
    (fun _ _ k => k) ((distinctB_correct _).mp on.2.2.1))
  have read := (act _ _ _ _ head).mp (NativeJoin.heads_available ok)
  have eq := old.1.2
  have room := small t (Nat.le_succ _)
  have after := small (t+1) le_rfl
  rw [show frame P.D.toTM P.cfg (t+1)=f from Elevator.Third.sim _ path] at after
  have w := eq.2.2.1
  have o := eq.2.2.2
  have first : v (.inr false)=data P.D.toTM P.cfg t (.work m.workHead) :=
    read.2 0 ((member _).mpr (w.trans_le room.2.1))
  have second : v (.inr true)=data P.D.toTM P.cfg t (.out m.outHead) :=
    read.2 1 ((member _).mpr (o.trans_le room.2.2))
  rw [w] at first
  rw [o] at second
  refine ⟨eq,first,second,fun i => old.2 i ((member _).mpr ?_)⟩
  fin_cases i
  · exact after.2.1
  exact after.2.2

theorem from_guard (good : Motion.Correct F)
    (path : P.D.toTM.reachesIn (t+1) P.cfg f) (live : f.state≠P.D.toTM.qhalt)
    (small : radius P.D.toTM P.cfg (t+1) R)
    (base : metaAtMost B (viewMeta P.cfg)) (limit : B+P.d<2^P.w)
    (act : ∀ i m a v, NativeFits P.w i m a →
      (inv P C i m a v=true ↔ (test F P.cfg (t+1) R).rel i m a v))
    (mask : Mask P C G t)
    (bad : ¬clears P.D P.w P.d P.cfg P.state G r) :
    let z := Motion.frame P.D.toTM P.cfg t
    ∃ m v, decodeTrialBits (k:=2) P.w P.state r=some (.closure t m (Slice.heads (viewMeta f)) v) ∧
      Staged.active P t m (Slice.heads (viewMeta f)) v ∧ Motion.same F m (viewMeta z) ∧
      v (.inr false)=(z.work 0).read ∧ v (.inr true)=z.output.read ∧
      ∀ i, v (.inl i)=viewCell z (Slice.heads (viewMeta f) i) := by
  have only : ¬clears P.D P.w P.d P.cfg P.state C r →
      ∃ m a v, decodeTrialBits (k:=2) P.w P.state r=some (.closure (t+1) m a v) := by
    intro no
    obtain ⟨m,a,v,dec,_⟩ := (fails_iff (P:=P) good path live small base limit act r).mp no
    exact ⟨m,a,v,dec⟩
  obtain ⟨m,a,v,dec,on,old,hit,target⟩ := incoming limit mask only bad
  have lt : t+1<2^P.w := lt_of_le_of_lt on.1 (by omega)
  have eq := endpoint path act lt (Stop.closureBound dec) hit target
  rw [eq] at dec on old
  exact ⟨m,v,dec,on,all_old path small act dec on old⟩

end Narrow

variable {j : ℕ} {A : TM j} {x : Qualified A} {f : Cfg 1 (machine A).toTM.Q}

theorem narrow (e : EndAt A x (t+1) R f C)
    (mask : ∀ i m a v, NativeFits (packet A x).w i m a →
      (inv (packet A x) G i m a v=true ↔
        inv (packet A x) C i m a v=true ∧ ¬(i=t+1 ∧ a=Slice.heads m)))
    (r : Bits) (bad : ¬clears (machine A) (packet A x).w (packet A x).d
        (packet A x).cfg (packet A x).state G r) :
    let P := packet A x
    let z := Motion.frame (machine A).toTM P.cfg t
    ∃ m v, decodeTrialBits (k:=2) P.w P.state r=some (.closure t m (Slice.heads (viewMeta f)) v) ∧
      Staged.active P t m (Slice.heads (viewMeta f)) v ∧ Motion.same (Physical.model A) m (viewMeta z) ∧
      v (.inr false)=(z.work 0).read ∧ v (.inr true)=z.output.read ∧
      ∀ i, v (.inl i)=viewCell z (Slice.heads (viewMeta f) i) := by
  exact Narrow.from_guard (P:=packet A x) (C:=C) (G:=G) (t:=t) (R:=R) (f:=f) (r:=r)
    (F:=Physical.model A) (B:=length A x+1) (Physical.correct A) e.path e.live e.small
    (Size.initial A x) (Size.spare A x) e.exactRead mask bad

theorem narrowAt (e : EndAt A x (t+1) R f C)
    (mask : Narrow.Mask (packet A x) C G t)
    {z : Cfg 1 (machine A).toTM.Q}
    (pre : (machine A).toTM.reachesIn t (packet A x).cfg z)
    (r : Bits) (bad : ¬clears (machine A) (packet A x).w (packet A x).d
        (packet A x).cfg (packet A x).state G r) :
    let P := packet A x
    ∃ m v, decodeTrialBits (k:=2) P.w P.state r=some (.closure t m (Slice.heads (viewMeta f)) v) ∧
      Staged.active P t m (Slice.heads (viewMeta f)) v ∧ Motion.same (Physical.model A) m (viewMeta z) ∧
      v (.inr false)=(z.work 0).read ∧ v (.inr true)=z.output.read ∧
      ∀ i, v (.inl i)=viewCell z (Slice.heads (viewMeta f) i) := by
  have hit := narrow (A:=A) (x:=x) (G:=G) (t:=t) e mask r bad
  dsimp only at hit
  rw [show frame (machine A).toTM (packet A x).cfg t=z from Elevator.Third.sim _ pre] at hit
  exact hit

end
end CoastlineQ.Own.Slice
#print axioms CoastlineQ.Own.Slice.Narrow.endpoint
#print axioms CoastlineQ.Own.Slice.Narrow.all_old
#print axioms CoastlineQ.Own.Slice.narrow
#print axioms CoastlineQ.Own.Slice.narrowAt
