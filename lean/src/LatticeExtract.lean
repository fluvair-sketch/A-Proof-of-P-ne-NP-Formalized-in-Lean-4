import CrossingJump
import LatticeDigits

/-! Extract a real raw circuit from any full answer, including a competing packet with a different description. Only the two physical INIT addresses are used. No assumption about parsing malformed strings is imposed. -/
namespace KnotRoundTrip.Next.OwnerRows
open scoped Classical
noncomputable section

namespace Cube
open Complexity Complexity.TM Complexity.CircuitCode
open CoastlineQ.Own
open PNPBlueprint.FixedAlternation
variable {j m k n t i : ℕ} {M : TM j} {u v : Digits m} {x y r : Word}

open PNPBlueprint.FixedAlternation.NativeSafety
variable {c : List Bool}
theorem strictCode (c y : List Bool) (p : (strictCircuitResult (pair c y)).head?.getD false=true) :
    ∃ C : RawCircuit, c=C.encode := by
  let x := pair c y
  have h : (strictCircuitResult x).head?.getD false=true := p
  have s : (strictCircuitResult x).length≤1 := by
    unfold strictCircuitResult checkedCircuitInnerResult
    split
    · split <;> simp
    simp
  cases H : strictCircuitResult x with
  | nil => simp [H] at h
  | cons i z =>
    have k : z=[] := by rw [H] at s; exact List.length_eq_zero_iff.mp (by simpa using s)
    subst z
    obtain ⟨C,_,hX,_⟩ := strictCircuitResult_sound _ _ H
    exact ⟨C,by simpa only [x,pairFst_pair] using congrArg pairFst hX⟩

theorem typed (v : Crossing.Full x c) : ∃ C : RawCircuit, c=C.encode := by
  let a := pairFst x
  let b := pairSnd x
  let u := rawStepPrefixWidth a
  let w := uniformShortClockWidth u 2 a b
  let D : TMDesc := ⟨u,0,0,[]⟩
  let B := compactPacketRadius 2 a b
  let d := 2^uniformShortClockExp 2 a b
  let m : Fin 2 → Writable := fun i => .work i.val
  have t : trialAtMost B d (.initial m : Trial 2 D.toTM.Q) := by
    intro i
    change i.val≤B+d
    exact ((Nat.le_of_lt i.isLt).trans (le_max_left _ _)).trans (Nat.le_add_right _ _)
  obtain ⟨r,l,h⟩ := nativeTrialCodecCovers D B d _ t
  have g : w=nativeTrialWidth D B d := uniformShortWidth_original D 2 a b
  rw [←g] at l h
  have p := ((Shore.applies x c r).mp (v.2 r l)).2
  have k := (rawInitTagOK_exact D w 2 r).mpr ⟨m,h⟩
  unfold Shore.rawTest uniformCompactWorker at p
  simp only [pairFst_pair,pairSnd_pair] at p
  change virtualTrialDispatcher w 2 u c (actualMeteredPhaseWord a)
    (uniformShortDeadlineBits u 2 a b) a b r=[true] at p
  have y : virtualInitArm w 2 c (actualMeteredPhaseWord a) a b r=[true] := by
    unfold virtualTrialDispatcher at p;rw [ite_eq_left k] at p;exact p
  unfold virtualInitArm at y
  have f : distinctB (initialAddr (k:=2) w r)=true := by
    rw [←decoded_initial_addr _ r m h,distinctB_correct]
    intro i j e;exact Fin.ext (Writable.work.inj e)
  rw [ite_eq_left ((initGuard_exact w c r l).mpr f)] at y
  exact strictCode c (virtualInitPayload w 2 (actualMeteredPhaseWord a) a b r) (List.cons.inj y).1

end Cube

end
end KnotRoundTrip.Next.OwnerRows
