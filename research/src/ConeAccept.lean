import ConeResult
import QuantLast

/-! For every admissible ORIGINAL packet, each row has a short
response. No assumptions on decider correctness or the presence
of a true rejecting run are needed. -/
namespace KnotRoundTrip.Next.Shore.Cone
open Complexity Finset
open scoped Classical
noncomputable section
variable {p r x : Bits} {n : ℕ} {S T U : Finset Bits} {F : Family}

open PNPBlueprint.FixedAlternation.NativeSafety
open CircuitCode
def white : RawCircuit := [⟨.or,0,0,false,true⟩]
def black : RawCircuit := []
theorem light (l : 0<x.length) : (strictCircuitResult (pair white.encode x)).head?.getD false=true := by
  have ok : RawCircuit.TopologicallyWellFormed x.length [] := by intro i;exact Fin.elim0 i
  have a := CoastlineQ.NativeJoin.original_bit ok (List.getElem?_eq_getElem l)
  have u := CoastlineQ.NativeJoin.output (CoastlineQ.NativeJoin.negative a a).2
  rw [show (x[0] || !x[0])=true by cases x[0] <;> rfl] at u
  exact (initStrictHead_exact white x).trans (congrArg (fun v : Option Bool => v.getD false) u)
theorem dark (x : Bits) : (strictCircuitResult (pair black.encode x)).head?.getD false=false := by
  rw [initStrictHead_exact];rfl

theorem init (w : ℕ) (h : 0<w) (p d n r : Bits) :
    virtualInitArm w 2 white.encode p d n r=[true] := by
  have l : 0<(virtualInitPayload w 2 p d n r).length := by
    simp only [virtualInitPayload,List.length_append,Nat.length_toBits];omega
  unfold virtualInitArm;split
  · rw [light l]
  rfl
theorem step (w u : ℕ) (d n e r : Bits) (a : rawStepTagOK w 2 u r) :
    virtualStepArm w 2 u white.encode d n e r=[true] := by
  have t := a.1
  unfold trialBitLength at t
  have h : 0<(slotSlice r (2+5*w) (2*(w+1))).length := by
    rw [slotSlice,List.length_take,List.length_drop];omega
  have m : 0<(stepSuccessorPieces w 2 r (virtualStepAction w 2 u d n r)).length := by
    simp only [stepSuccessorPieces,List.length_append];omega
  unfold virtualStepArm;split
  · rw [light m]
  rfl
theorem dispatch (w u : ℕ) (h : 0<w) (z e d n r : Bits) :
    ∃ c : Bits, c.length≤7 ∧ virtualTrialDispatcher w 2 u c z e d n r=[true] := by
  by_cases a : rawInitTagOK w 2 r
  · refine ⟨white.encode,by decide,?_⟩
    rw [virtualTrialDispatcher,ite_eq_left a,init _ h]
  by_cases b : rawStepTagOK w 2 u r
  · refine ⟨white.encode,by decide,?_⟩
    rw [virtualTrialDispatcher,ite_eq_right a,ite_eq_left b,step _ _ _ _ _ _ b]
  refine ⟨black.encode,by decide,?_⟩
  rw [virtualTrialDispatcher,ite_eq_right a,ite_eq_right b]
  split
  · unfold rawForbidLiteralArm;split
    · rw [dark];rfl
    rfl
  rfl

theorem minimum (e : p∈dom) : 2≤p.length := by
  have h := e.1
  change p=pair (pairFst p) (pairSnd p) at h
  exact (show 2≤(pair (pairFst p) (pairSnd p)).length by rw [pair_length];omega).trans_eq
    (congrArg List.length h.symm)

theorem singleton (e : p∈dom) (r : Bits) : fits p {r} := by
  let d := pairFst p
  let n := pairSnd p
  let u := rawStepPrefixWidth d
  let w := uniformShortClockWidth u 2 d n
  have h : 0<w := lt_of_lt_of_le (Nat.succ_pos _) (le_max_left _ _)
  obtain ⟨c,k,t⟩ := dispatch w u h (actualMeteredPhaseWord d) (uniformShortDeadlineBits u 2 d n) d n r
  refine ⟨c,k.trans (le_trans (by decide : 7≤2^3) (Nat.pow_le_pow_left (minimum e) _)),?_⟩
  intro y g;rw [mem_singleton.mp g,rawTest,uniformCompactWorker]
  simp only [pairSnd_pair,pairFst_pair]
  exact t

end
end KnotRoundTrip.Next.Shore.Cone
