import OwnSliceNarrow

/-! Converse to the narrowing lemma. Four true old letters suffice
to activate every ordered KEEP premise. Equal projected control gives
the same two successor heads; the real radius keeps them in range. -/
namespace CoastlineQ.Own.Slice
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next.Coast.Native
open Quant Motion
open NativeJoin (prior Old)
open scoped Classical
noncomputable section

namespace Narrow
variable {P : Packet} {C G : RawCircuit} {t R B : ℕ} {r : Bits}
    {F : Motion.Model P.D.toTM} {f : Cfg 1 P.D.toTM.Q}
    {m : Meta P.D.toTM.Q} {v : Old} {a : Addr}

def ExactOld (P : Packet) (F : Motion.Model P.D.toTM) (t : ℕ)
    (m : Meta P.D.toTM.Q) (a : Addr) (v : Old) :=
  let z := frame P.D.toTM P.cfg t
  Motion.same F m (viewMeta z) ∧ v (.inr false)=(z.work 0).read ∧
    v (.inr true)=z.output.read ∧ ∀ j, v (.inl j)=viewCell z (a j)

theorem all_premises (act : ∀ i q b w, NativeFits P.w i q b →
      (inv P C i q b w=true ↔ (test F P.cfg (t+1) R).rel i q b w))
    (dec : decodeTrialBits (k:=2) P.w P.state r=some (.closure t m a v))
    (real : ExactOld P F t m a v) : prior (inv P C) t m a v=true := by
  obtain ⟨eq,work,out,cells⟩ := real
  have fit := (Early.oldFits dec).1
  have addr (k : Fin 2 ⊕ Bool) : addressAtMost (2^P.w-1) (extendAddr m a k) := by
    cases k with
    | inl s => exact fit.2.2.2.2 s
    | inr b =>
      cases b
      · exact Nat.le_sub_one_of_lt fit.2.2.1
      exact Nat.le_sub_one_of_lt fit.2.2.2.1
  have value (k : Fin 2 ⊕ Bool) : v k=data P.D.toTM P.cfg t (extendAddr m a k) := by
    cases k with
    | inl s => exact cells s
    | inr b =>
      cases b
      · change _=data P.D.toTM P.cfg t (.work m.workHead)
        rw [eq.2.2.1]
        exact work
      change _=data P.D.toTM P.cfg t (.out m.outHead)
      rw [eq.2.2.2]
      exact out
  rw [prior,testAllKeep_iff]
  intro u mem
  dsimp only
  split
  · apply (act _ _ _ _ ⟨fit.1,fit.2.1,fit.2.2.1,fit.2.2.2.1,fun i => addr (keepSelector u mem i)⟩).mpr
    exact ⟨⟨Nat.le_succ _,eq⟩,fun i _ => value (keepSelector u mem i)⟩
  rfl

theorem reverse (good : Motion.Correct F)
    (path : P.D.toTM.reachesIn (t+1) P.cfg f)
    (base : metaAtMost B (viewMeta P.cfg)) (limit : B+P.d<2^P.w)
    (act : ∀ i q b w, NativeFits P.w i q b →
      (inv P C i q b w=true ↔ (test F P.cfg (t+1) R).rel i q b w))
    (mask : Mask P C G t)
    (dec : decodeTrialBits (k:=2) P.w P.state r=some (.closure t m (Slice.heads (viewMeta f)) v))
    (on : Staged.active P t m (Slice.heads (viewMeta f)) v)
    (real : ExactOld P F t m (Slice.heads (viewMeta f)) v) :
    ¬clears P.D P.w P.d P.cfg P.state G r := by
  have all := (old_iff mask dec).mpr ⟨Nat.ne_of_lt (Nat.lt_succ_self t),all_premises act dec real⟩
  obtain ⟨eq,work,out,_⟩ := real
  obtain ⟨trueNext,_⟩ := Motion.true_step path (Nat.lt_succ_self t)
  have next : Motion.same F (Staged.after P m v) (ctrl P.D.toTM P.cfg (t+1)) := by
    rw [Staged.after,NativeJoin.future,work,out,trueNext]
    exact (Motion.match_step good P.cfg.input.cells _ _ eq on.2.1 _ _).1
  obtain ⟨i,w,o⟩ := Motion.visible base path le_rfl next
  have low : B+(t+1)<2^P.w := lt_of_le_of_lt (Nat.add_le_add_left on.1 _) limit
  have fit : NativeFits P.w (t+1) (Staged.after P m v) (Slice.heads (viewMeta f)) :=
    ⟨by omega,i.trans_lt low,w.trans_lt low,o.trans_lt low,Stop.closureBound dec⟩
  have target : Slice.heads (viewMeta f)=Slice.heads (Staged.after P m v) := by
    rw [Motion.ctrl,show frame P.D.toTM P.cfg (t+1)=f from Elevator.Third.sim _ path] at next
    rw [Slice.heads,Slice.heads,next.2.2.1,next.2.2.2]
  intro clear
  change testTrialBits P.D.toTM P.cfg P.d P.w P.state (inv P G) r=true at clear
  rw [testTrialBits_valid _ _ _ _ _ _ _ _ dec] at clear
  have hit := (Stop.transition P (inv P G) t m _ v).mp clear on all
  exact ((mask _ _ _ _ fit).mp hit).2 ⟨rfl,target⟩
end Narrow

variable {j t R : ℕ} {A : TM j} {x : Qualified A}
    {C G : RawCircuit} {f : Cfg 1 (machine A).toTM.Q}

theorem narrow_iff (e : EndAt A x (t+1) R f C) (mask : Narrow.Mask (packet A x) C G t)
    (r : Bits) :
    let P := packet A x
    let z := Motion.frame (machine A).toTM P.cfg t
    ¬clears (machine A) P.w P.d P.cfg P.state G r ↔
    ∃ m v, decodeTrialBits (k:=2) P.w P.state r=some (.closure t m (Slice.heads (viewMeta f)) v) ∧
      Staged.active P t m (Slice.heads (viewMeta f)) v ∧ Motion.same (Physical.model A) m (viewMeta z) ∧
      v (.inr false)=(z.work 0).read ∧ v (.inr true)=z.output.read ∧
      ∀ i, v (.inl i)=viewCell z (Slice.heads (viewMeta f) i) := by
  refine ⟨narrow (A:=A) (x:=x) (G:=G) (t:=t) e mask r,?_⟩
  rintro ⟨m,v,d,on,trueOld⟩
  exact Narrow.reverse (P:=packet A x) (C:=C) (G:=G) (t:=t) (R:=R) (f:=f) (r:=r) (m:=m)
    (v:=v) (F:=Physical.model A) (B:=length A x+1) (Physical.correct A) e.path
    (Size.initial A x) (Size.spare A x) e.exactRead mask d on trueOld

end
end CoastlineQ.Own.Slice
#print axioms CoastlineQ.Own.Slice.Narrow.reverse
#print axioms CoastlineQ.Own.Slice.narrow_iff
