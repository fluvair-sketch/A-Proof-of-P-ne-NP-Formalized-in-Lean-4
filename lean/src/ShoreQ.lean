import ShoreCore
import PNPBlueprint.SingleClockActualCompactCofinalReduction

/-! The original Q. No extra domain restriction is inserted.
A successful malformed candidate cannot evade the INIT test. -/
namespace KnotRoundTrip.Next.Shore
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation.NativeSafety
open Coast.Native (Park short N wires deadline checkpoint)
open scoped Classical
noncomputable section
variable {D : TMDesc} {k t w j : ℕ}

noncomputable def Q := actualCompactQ 2 (Polynomial.X^3)

theorem in_level : Q∈SigmaP 2 :=
  actualUniformCompactLanguage_SigmaP_two _ _

set_option maxHeartbeats 1200000 in
theorem extracted (D : TMDesc) (code : Bits)
    (h : ∀ row : Bits, row.length=uniformCompactRowLength 2 (short D) →
      uniformCompactWorker actualMeteredPhaseWord 2 (pair (pair (short D) code) row)=[true]) :
    ∃ C : RawCircuit, code=C.encode := by
  let w := wires D
  let B := compactPacketRadius 2 (encodeDesc D) (encodeDesc D).length.bits
  let d := 2^uniformShortClockExp 2 (encodeDesc D) (encodeDesc D).length.bits
  let a : Fin 2 → Writable := fun i => .work i.val
  have u : trialAtMost B d (.initial a : Trial 2 D.toTM.Q) := by
    intro i
    change i.val≤B+d
    exact ((Nat.le_of_lt i.isLt).trans (le_max_left _ _)).trans (Nat.le_add_right _ _)
  obtain ⟨row,l,t⟩ := nativeTrialCodecCovers D B d _ u
  have e : w=nativeTrialWidth D B d :=
    (depth D).symm.trans (uniformShortWidth_original D 2 (encodeDesc D) (encodeDesc D).length.bits)
  rw [←e] at l t
  have r := h row (l.trans (shape D).symm)
  have f := (rawInitTagOK_exact D w 2 row).mpr ⟨a,t⟩
  unfold uniformCompactWorker short at r
  simp only [pairFst_pair,pairSnd_pair,known,depth] at r
  have y : virtualInitArm w 2 code (actualMeteredPhaseWord (encodeDesc D)) (encodeDesc D)
      (encodeDesc D).length.bits row = [true] := by
    unfold virtualTrialDispatcher at r
    rw [ite_eq_left f] at r;exact r
  unfold virtualInitArm at y
  have v := decoded_initial_addr _ row a t
  have j : distinctB (initialAddr (k:=2) w row)=true := by
    rw [←v,distinctB_correct]
    intro i k o;exact Fin.ext (Writable.work.inj o)
  rw [ite_eq_left ((initGuard_exact w code row l).mpr j)] at y
  let x := pair code (virtualInitPayload w 2 (actualMeteredPhaseWord (encodeDesc D))
    (encodeDesc D) (encodeDesc D).length.bits row)
  have b : (strictCircuitResult x).head?.getD false=true := (List.cons.inj y).1
  have s : (strictCircuitResult x).length≤1 := by
    unfold strictCircuitResult checkedCircuitInnerResult
    split
    · split <;> simp
    simp
  cases H : strictCircuitResult x with
  | nil => simp [H] at b
  | cons i p =>
    have k : p=[] := by rw [H] at s;exact List.length_eq_zero_iff.mp (by simpa using s)
    subst p
    obtain ⟨C,_,hX,_⟩ := strictCircuitResult_sound _ _ H
    exact ⟨C,by simpa only [x,pairFst_pair] using congrArg pairFst hX⟩

theorem faithful (h : Starts D) :
    short D∈Q ↔ Coast.Native.Certified D := by
  constructor
  · rintro ⟨_,code,l,r⟩
    obtain ⟨C,rfl⟩ := extracted D code r
    refine ⟨C,by simpa only [N,Polynomial.eval_pow,Polynomial.eval_X] using l,fun row p => ?_⟩
    have t := r row (p.trans (shape D).symm)
    rw [checker h C] at t
    exact (List.cons.inj t).1
  rintro ⟨C,l,r⟩
  refine ⟨valid_packet D,C.encode,by simpa only [N,Polynomial.eval_pow,Polynomial.eval_X] using l,
    fun row p => ?_⟩
  rw [checker h C];exact congrArg (fun b => [b]) (r row (p.trans (shape D)))

theorem exclude (h : Starts D) {f : Cfg 1 D.toTM.Q}
    (a : D.toTM.reachesIn t (checkpoint D) f) (b : t≤deadline D)
    (c : D.toTM.halted f) (p : f.output.cells 1=Γ.one) : short D∉Q :=
  fun s => Coast.Native.exclusion ((faithful h).mp s) a b c p
end
end KnotRoundTrip.Next.Shore
