import PivotResult

/-! A successful earlier prefix includes a valid distinct INIT.
The extraction argument is adapted from SingleClockUniformCompactNativeFaithfulness,
lines 56–117, with the hypothesis restricted to physical INIT tags. -/
namespace KnotRoundTrip.Next.Shore.Pivot
open Complexity Complexity.TM
open PNPBlueprint.FixedAlternation.NativeSafety
open scoped Classical
noncomputable section
variable {x y z p r c : Bits} {d j k t w u b : ℕ} {D : TMDesc}

open Complexity.CircuitCode PNPBlueprint.FixedAlternation
theorem single_init {j : Nat} (D : TM j) (k pad : Nat)
    (phaseReader : List Bool → List Bool) :
    ∃ row : List Bool, row.length = uniformCompactRowLength k (selfPacket (nativePackedCompilerTM D) pad) ∧
      row.take 2=[false,false] ∧ ∀ code,
      uniformCompactWorker phaseReader k (pair (pair (selfPacket (nativePackedCompilerTM D) pad) code) row) = [true] →
      ∃ C : RawCircuit, code = C.encode := by
  classical
  let raw := fixedNativeDesc D
  let junk := List.replicate pad false
  let desc := encodeDesc raw
  let total := (desc++junk).length.bits
  let w := uniformShortClockWidth raw.w k desc total
  let d := 2^(uniformShortClockExp k desc total)
  let B := compactPacketRadius k desc total
  let a : Fin k → Writable := fun i => .work i.val
  have htrial : trialAtMost B d (.initial a : Trial k raw.toTM.Q) := by
    intro i
    change i.val ≤ B+d
    exact ((Nat.le_of_lt i.isLt).trans (le_max_left _ _)).trans (Nat.le_add_right _ _)
  obtain ⟨row,hlen,hdec⟩ := nativeTrialCodecCovers raw B d (.initial a) htrial
  have hw : w = nativeTrialWidth raw B d := uniformShortWidth_original raw k desc total
  rw [← hw] at hlen hdec
  have hinit := (rawInitTagOK_exact raw w k row).mpr ⟨a,hdec⟩
  refine ⟨row,hlen.trans (uniformCanonicalWorker_row_length D k pad).symm,hinit.2,?_⟩
  intro code hpass
  unfold uniformCompactWorker selfPacket selfPadded selfDesc at hpass
  simp only [pairFst_pair,pairSnd_pair] at hpass
  have hwidth : rawStepPrefixWidth desc = raw.w := by
    have H := rawStepPrefixWidth_exact raw []
    rw [List.append_nil] at H
    exact H
  change virtualTrialDispatcher (uniformShortClockWidth (rawStepPrefixWidth desc) k desc total)
    k (rawStepPrefixWidth desc) code (phaseReader desc)
      (uniformShortDeadlineBits (rawStepPrefixWidth desc) k desc total) desc total row = [true] at hpass
  rw [hwidth] at hpass
  unfold virtualTrialDispatcher at hpass
  have hP : virtualInitArm w k code (phaseReader desc) desc total row = [true] := by
    rw [ite_eq_left hinit] at hpass
    exact hpass
  unfold virtualInitArm at hP
  have ha := decoded_initial_addr _ row a hdec
  have hdist : distinctB (initialAddr (k:=k) w row) = true := by
    rw [← ha,distinctB_correct]
    intro i j e
    exact Fin.ext (Writable.work.inj e)
  rw [ite_eq_left ((initGuard_exact w code row hlen).mpr hdist)] at hP
  let x := pair code (virtualInitPayload w k (phaseReader desc) desc total row)
  have hbit : (strictCircuitResult x).head?.getD false = true :=
    (List.cons.inj hP).1
  have hxlen : (strictCircuitResult x).length ≤ 1 := by
    unfold strictCircuitResult checkedCircuitInnerResult
    split
    · split <;> simp
    · simp
  cases H : strictCircuitResult x with
  | nil => simp [H] at hbit
  | cons b bs =>
    have hbs : bs = [] := by
      rw [H] at hxlen
      apply List.length_eq_zero_iff.mp
      exact Nat.le_zero.mp (Nat.le_of_succ_le_succ hxlen)
    rw [hbs] at H
    obtain ⟨C,x',hX,_⟩ := strictCircuitResult_sound _ _ H
    exact ⟨C,by simpa only [x,pairFst_pair] using congrArg pairFst hX⟩


theorem init_only {j : Nat} (D : TM j) (k pad : Nat)
    (phaseReader : List Bool → List Bool) (code : List Bool)
    (h : ∀ row, row.length = uniformCompactRowLength k (selfPacket (nativePackedCompilerTM D) pad) →
      row.take 2=[false,false] →
      uniformCompactWorker phaseReader k (pair (pair (selfPacket (nativePackedCompilerTM D) pad) code) row) = [true]) :
    ∃ C : RawCircuit, code = C.encode := by
  obtain ⟨row,w,t,g⟩ := single_init D k pad phaseReader
  exact g code (h row w t)

variable {A : TM k} {pad : ℕ}
theorem zero {Y : CoastlineQ.Quant.Packet} {F : Verdict.Rule Y.D.toTM}
    (l : x.take 2=[false,false]) : weight Y F x=0 := by
  have tag : Coast.Native.readNatField x 0 2=0 := by
    rw [Coast.Native.readNatField,List.drop_zero,l];rfl
  rw [weight];split
  · next e =>
    obtain ⟨_,_,_,_,_,g,_⟩ := e
    unfold Coast.Native.decodeTrialBits at g
    split at g
    · cases g
    dsimp only at g
    rw [tag] at g;cases g
  rfl

theorem raw {U : Finset Bits} (m : rows (page A pad) U)
    (t : Cut.ghost (Verdict.pack A pad) (Verdict.rule A) 0 r)
    (u : contender (page A pad) U (order A pad) r c) :
    ∃ G : RawCircuit, c=G.encode := by
  refine init_only A 2 pad actualMeteredPhaseWord _ ?_
  intro x l y
  have j : weight (Verdict.pack A pad) (Verdict.rule A) x<
      weight (Verdict.pack A pad) (Verdict.rule A) r :=
    lt_of_eq_of_lt (zero y) (lt_trans Nat.zero_lt_one (timed.mp t))
  exact u.2 _ (Finset.mem_filter.mpr ⟨(m _).mpr l,ordered (p:=page A pad) l j⟩)

end
end KnotRoundTrip.Next.Shore.Pivot
