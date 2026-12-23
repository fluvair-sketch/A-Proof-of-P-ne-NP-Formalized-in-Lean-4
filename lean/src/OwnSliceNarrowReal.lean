import OwnSliceNarrowIff
import OwnReach

/-! A canonical genuine failure, before choosing a circuit. There is
no requirement here that the computation rejects or that its next
state is live. The same decoded row works for all the indicated codes. -/
namespace CoastlineQ.Own.Slice
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next.Coast.Native
open Quant Motion
open NativeJoin (prior Old)
open scoped Classical
noncomputable section

variable {P : Packet} {t : ℕ} {z f : Cfg 1 P.D.toTM.Q}
    {r : Bits} {C G : RawCircuit}

def actualOld {Q : Type} (z f : Cfg 1 Q) : Old :=
  fun k => viewCell z (extendAddr (viewMeta z) (Slice.heads (viewMeta f)) k)

def actualRow {Q : Type} (t : ℕ) (z f : Cfg 1 Q) : Trial 2 Q :=
  .closure t (viewMeta z) (Slice.heads (viewMeta f)) (actualOld z f)

def acceptsTrue (P : Packet) (C : RawCircuit) (t : ℕ) (z : Cfg 1 P.D.toTM.Q) :=
  ∀ a : Addr, NativeFits P.w t (viewMeta z) a → Function.Injective a →
    inv P C t (viewMeta z) a (fun i => viewCell z (a i))=true

namespace Narrow

theorem actual_active (step : P.D.toTM.step z=some f) (time : t<P.d) :
    Staged.active P t (viewMeta z) (Slice.heads (viewMeta f)) (actualOld z f) := by
  refine ⟨time,P.D.toTM.state_ne_qhalt_of_step step,(distinctB_correct _).mpr ?_,
    (consistentB_correct _ _).mpr (fun i j e => congrArg (viewCell z) e)⟩
  intro i j e
  fin_cases i <;> fin_cases j <;> first | rfl | contradiction

theorem actual_prior (dec : decodeTrialBits (k:=2) P.w P.state r=some (actualRow t z f))
    (ok : acceptsTrue P C t z) :
    prior (inv P C) t (viewMeta z) (Slice.heads (viewMeta f)) (actualOld z f)=true := by
  let a := Slice.heads (viewMeta f)
  have fit : NativeFits P.w t (viewMeta z) a := (Early.oldFits dec).1
  have bound (k : Fin 2 ⊕ Bool) : addressAtMost (2^P.w-1) (extendAddr (viewMeta z) a k) := by
    cases k with
    | inl i => exact fit.2.2.2.2 i
    | inr b =>
      cases b
      · exact Nat.le_sub_one_of_lt fit.2.2.1
      exact Nat.le_sub_one_of_lt fit.2.2.2.1
  rw [prior,testAllKeep_iff]
  intro u mem
  dsimp only
  split
  · next d =>
    exact ok _ ⟨fit.1,fit.2.1,fit.2.2.1,fit.2.2.2.1,fun i => bound (keepSelector u mem i)⟩
      ((distinctB_correct _).mp d)
  rfl

/-- Even on the genuine row, an arbitrary relative mask need not
fail if its underlying circuit drops some true premise. This is
the exact necessary and sufficient condition. -/
theorem actual_iff (pre : P.D.toTM.reachesIn t P.cfg z) (step : P.D.toTM.step z=some f)
    (time : t<P.d) (fit : NativeFits P.w (t+1) (viewMeta f) (Slice.heads (viewMeta f)))
    (dec : decodeTrialBits (k:=2) P.w P.state r=some (actualRow t z f))
    (mask : Mask P C G t) :
    ¬clears P.D P.w P.d P.cfg P.state G r ↔
      prior (inv P C) t (viewMeta z) (Slice.heads (viewMeta f)) (actualOld z f)=true := by
  have on := actual_active (P:=P) step time
  have sharp : Staged.after P (viewMeta z) (actualOld z f)=viewMeta f :=
    (exactLocalStep step (TM.input_cells_eq_of_reachesIn pre)).2.1.symm
  change (¬testTrialBits P.D.toTM P.cfg P.d P.w P.state (inv P G) r=true) ↔ _
  rw [testTrialBits_valid _ _ _ _ _ _ _ _ dec,actualRow,Stop.transition]
  constructor
  · intro no
    by_contra miss
    exact no (fun _ priorG => (miss ((old_iff mask dec).mp priorG).2).elim)
  intro yes pass
  have hit := pass on ((old_iff mask dec).mpr ⟨Nat.ne_of_lt (Nat.lt_succ_self t),yes⟩)
  rw [sharp] at hit
  exact ((mask _ _ _ _ fit).mp hit).2 ⟨rfl,rfl⟩

end Narrow

/-- The witness row is selected solely from the original packet and
the true edge, before either the base or masked code is quantified. -/
theorem real_failure (codec : Stop.Codec P)
    (space : ∃ B, metaAtMost B (viewMeta P.cfg) ∧ B+P.d<2^P.w)
    (pre : P.D.toTM.reachesIn t P.cfg z) (step : P.D.toTM.step z=some f) (time : t<P.d) :
    ∃ r∈rows P, decodeTrialBits (k:=2) P.w P.state r=some (actualRow t z f) ∧
      ∀ C G, Narrow.Mask P C G t → acceptsTrue P C t z →
        ¬clears P.D P.w P.d P.cfg P.state G r := by
  obtain ⟨B,start,full,cover⟩ := Reach.capacity codec space
  have previous := probeExactRadius ((probeExact_iff _ _ _ _).mpr pre) start
  have run := P.D.toTM.reachesIn_snoc pre step
  obtain ⟨i,w,o⟩ := probeExactRadius ((probeExact_iff _ _ _ _).mpr run) start
  have limit : B+P.d<2^P.w := full.trans_lt (Nat.sub_lt (Nat.two_pow_pos _) (by decide))
  have loc (j : Fin 2) : addressAtMost (B+P.d) (Slice.heads (viewMeta f) j) := by
    have le : B+(t+1)≤B+P.d := Nat.add_le_add_left time _
    fin_cases j
    · exact w.trans le
    exact o.trans le
  obtain ⟨r,size,dec⟩ := cover (actualRow t z f) ⟨time,previous,loc⟩
  have good : NativeFits P.w (t+1) (viewMeta f) (Slice.heads (viewMeta f)) :=
    ⟨by omega,by omega,by omega,by omega,by rw [←full];exact loc⟩
  refine ⟨r,size,dec,fun C G mask accepts => ?_⟩
  exact (Narrow.actual_iff pre step time good dec mask).mpr (Narrow.actual_prior dec accepts)

theorem accepts_of_read {F : Model P.D.toTM} {R : ℕ}
    (pre : P.D.toTM.reachesIn t P.cfg z)
    (act : ∀ i m a v, NativeFits P.w i m a →
      (inv P C i m a v=true ↔ (test F P.cfg (t+1) R).rel i m a v)) :
    acceptsTrue P C t z := by
  intro a fit _
  apply (act _ _ _ _ fit).mpr
  have eq : frame P.D.toTM P.cfg t=z := Elevator.Third.sim _ pre
  refine ⟨⟨Nat.le_succ _,?_⟩,fun i _ => ?_⟩
  · rw [ctrl,eq]
    exact ⟨rfl,rfl,rfl,rfl⟩
  rw [data,eq]

theorem masked_failure {F : Model P.D.toTM} {R : ℕ} (codec : Stop.Codec P)
    (space : ∃ B, metaAtMost B (viewMeta P.cfg) ∧ B+P.d<2^P.w)
    (pre : P.D.toTM.reachesIn t P.cfg z) (step : P.D.toTM.step z=some f) (time : t<P.d)
    (act : ∀ i m a v, NativeFits P.w i m a →
      (inv P C i m a v=true ↔ (test F P.cfg (t+1) R).rel i m a v))
    (mask : Narrow.Mask P C G t) :
    ∃ r∈rows P, decodeTrialBits (k:=2) P.w P.state r=some (actualRow t z f) ∧
      ¬clears P.D P.w P.d P.cfg P.state G r := by
  obtain ⟨u,m,d,h⟩ := real_failure codec space pre step time
  exact ⟨u,m,d,h C G mask (accepts_of_read pre act)⟩

end
end CoastlineQ.Own.Slice
#print axioms CoastlineQ.Own.Slice.Narrow.actual_iff
#print axioms CoastlineQ.Own.Slice.real_failure
#print axioms CoastlineQ.Own.Slice.masked_failure
