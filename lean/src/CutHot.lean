import CutMotion

/-! The state singled out by the control invariant really is a
writer on all read symbols. At output address 1 it cannot occur on
the negative trace, regardless of which cell contents are proposed. -/
namespace KnotRoundTrip.Next.Shore.Cut
open Complexity Complexity.TM Complexity.CircuitCode
open Coast.Native
open CoastlineQ.Quant
open CoastlineQ.Quant.Early
open CoastlineQ.NativeJoin (prior prior_at heads_available Loc Old)
open scoped Classical
noncomputable section
variable {P : Packet} {j t u H n k B G : ℕ} {r : Bits}
  {m : Meta P.D.toTM.Q} {a : Addr} {v : Old}
  {A : BoolInv 2 P.D.toTM.Q} {C : RawCircuit}

open Verdict (keep entry)
variable {F : Verdict.Rule P.D.toTM}

open PNPBlueprint.FixedAlternation
open PNPBlueprint.FixedAlternation.NativeSafety (fixedNativeDesc)
open Verdict (built rule thenRun fused transport last)
variable {M L : TM 1}
def Author (F : Verdict.Rule M) :=
  F.hot≠M.qhalt ∧ ∀ i w o,
    let d := M.δ F.hot i (fun _ => w) o
    d.1=M.qhalt ∧ d.2.2.1.toΓ=Γ.one

theorem finalizer (k : ℕ) : Author (last k) := by
  refine ⟨fun h => (by decide : (4 : Fin 6)≠5) (congrArg Prod.fst h),fun _ _ _ => ?_⟩
  exact ⟨rfl,rfl⟩

theorem seq (L : TM 1) {F : Verdict.Rule M} (h : Author F) :
    Author (thenRun L F) := by
  refine ⟨fun e => h.1 (Sum.inr.inj e),fun i w o => ?_⟩
  have b := h.2 i w o
  simp only [thenRun,Verdict.extend,seqTM,ite_eq_right h.1]
  exact ⟨congrArg Sum.inr b.1,b.2⟩
theorem glue (L : TM 1) {F : Verdict.Rule M} (h : Author F) :
    Author (fused L F) :=
  ⟨fun e => h.1 (Sum.inr.inj e),fun i w o =>
    ⟨congrArg Sum.inr (h.2 i w o).1,(h.2 i w o).2⟩⟩
theorem encode {F : Verdict.Rule M} (h : Author F) : Author (transport F) := by
  refine ⟨?_,fun i w o => ?_⟩
  · rw [←Verdict.halt]
    exact fun g => h.1 (Verdict.injective M g)
  have v := Verdict.transition M F.hot i w o
  exact ⟨v.1.trans ((congrArg (Verdict.index _) (h.2 i w o).1).trans (Verdict.halt M)),
    (congrArg Γw.toΓ v.2).trans (h.2 i w o).2⟩
theorem author (D : TM k) : Author (rule D) :=
  encode (seq nativePacketPrepTM (glue cleanupReplayTM
    (seq (packedPacketReplayTM D) (finalizer k))))

theorem not_here (h : Negative P.D P.w P.d P.cfg) (f : Author F) (t : ℕ)
    (who : (states P t).state=F.hot) : (states P t).outHead≠1 := by
  intro one
  have nh : ¬P.D.toTM.halted (frame P t) := fun e => f.1 (who.symm.trans e)
  obtain ⟨_,state,cell⟩ := exactLocalStep (moving nh) rfl
  let c := frame P t
  have a := f.2 (c.input.cells c.input.head) ((c.work 0).cells (c.work 0).head)
    (c.output.cells c.output.head)
  have endState : P.D.toTM.halted (frame P (t+1)) := by
    change (viewMeta _).state=P.D.toTM.qhalt
    rw [state]
    unfold nextMeta
    dsimp only
    unfold states at who
    rw [who]
    exact a.1
  apply safe h (t+1) endState
  rw [cell,nextCell]
  unfold states at one who
  rw [ite_eq_left ⟨by omega,one.symm⟩,who]
  exact a.2

end
end KnotRoundTrip.Next.Shore.Cut
