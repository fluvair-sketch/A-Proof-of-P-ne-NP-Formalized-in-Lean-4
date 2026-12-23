import CoastProbe
import CoastFrame
import CoastBudget

/-! The zero-pad checkpoint forced by the original packet code
on the parked family. No change of the guard budget or deadline.
The separate connection to the external Meter is documented in
the accompanying paper. -/
namespace KnotRoundTrip.Next.Coast.Native
open Complexity Complexity.TM Complexity.CircuitCode
open scoped Classical
noncomputable section
variable {k t j w d B T : ℕ} {raw : TMDesc}

def short (raw : TMDesc) := pair (encodeDesc raw) (encodeDesc raw).length.bits
def N (raw : TMDesc) := (short raw).length
def wires (raw : TMDesc) := 2*N raw+3
def deadline (raw : TMDesc) := 2^(2*N raw+2)
def line (x : Bits) : Tape := ⟨x.length+1,(Tape.init (x.map Γ.ofBool)).cells⟩
def checkpoint (raw : TMDesc) : Cfg 1 raw.toTM.Q :=
  ⟨raw.toTM.qstart,line (encodeDesc raw),fun _ => line (encodeDesc raw).length.bits,line (short raw)⟩
def Certified (raw : TMDesc) :=
  ∃ C : RawCircuit, C.encode.length≤(N raw)^3 ∧
    ∀ r : Bits, r.length=trialBitLength 2 (wires raw) →
      clears raw (wires raw) (deadline raw) (checkpoint raw) (nativeTrialDecodeState raw) C r

theorem room (raw : TMDesc) : raw.w≤(encodeDesc raw).length := by
  simp only [encodeDesc,TMDesc.syms,List.flatMap_append,List.length_append,List.length_flatMap,
    List.flatMap_cons,List.flatMap_nil,List.append_nil,Γw.length_encode]
  have q : ∀ a : List Γw, (a.map (fun t => t.encode.length)).sum=2*a.length := by
    intro a;induction a with
    | nil => simp
    | cons t a ih => rw [List.map_cons,List.sum_cons,Γw.length_encode,ih,List.length_cons];omega
  have t := q (bitsToSyms (Nat.toBits raw.w raw.qstart))
  rw [bitsToSyms_length,Nat.length_toBits] at t
  simp only [Γw.length_encode] at t
  omega

theorem state_fits (raw : TMDesc) : raw.w<wires raw := by
  have := room raw
  rw [wires,N,short,pair_length];omega
theorem sizes (raw : TMDesc) :
    radius (encodeDesc raw) (encodeDesc raw).length.bits=N raw+1 ∧
    exponent (encodeDesc raw) (encodeDesc raw).length.bits=2*N raw+2 ∧
    clock raw.w (encodeDesc raw) (encodeDesc raw).length.bits=wires raw ∧
    width (wires raw)=14*N raw+27 ∧ trialBitLength 2 (wires raw)=14*N raw+33 :=
  by
    obtain ⟨a,b,c,d,e⟩ := original_width (total:=(encodeDesc raw).length.bits) raw.w (room raw)
    rw [c] at d e
    exact ⟨a,b,c,d,e⟩

theorem heads_fit (raw : TMDesc) : metaAtMost (N raw+1) (viewMeta (checkpoint raw)) := by
  simp only [metaAtMost,viewMeta,checkpoint,line,N,short,pair_length];omega

theorem time_fits (raw : TMDesc) : N raw+1+deadline raw<2^wires raw := by
  have h : 2*N raw+2<2^(2*N raw+2) := Nat.lt_two_pow_self
  rw [wires,deadline,show 2*N raw+3=2*N raw+2+1 from rfl,Nat.pow_succ 2 (2*N raw+2)];omega

theorem exclusion (h : Certified raw) {f : Cfg 1 raw.toTM.Q}
    (r : raw.toTM.reachesIn T (checkpoint raw) f) (e : T≤deadline raw)
    (s : raw.toTM.halted f) : f.output.cells 1≠Γ.one := by
  obtain ⟨C,_,p⟩ := h
  refine boundedRawTrial_rejects_of_state_and_width _ _ _ (N raw+1) (deadline raw) T (wires raw)
    (invariantOfCode (k:=2) raw (wires raw) C) (nativeTrialDecodeState raw)
    (fun q : raw.toTM.Q => q.val) ?_ ?_ (time_fits _) (by decide) ?_ (heads_fit _) r e s p
  · intro z
    rw [nativeTrialDecodeState,dite_eq_left z.isLt];exact congrArg some (Fin.ext rfl)
  · intro z
    exact (Nat.le_of_lt_succ z.isLt).trans_lt (Nat.pow_lt_pow_right (by decide) (state_fits raw))
  unfold N short;rw [pair_length];omega

theorem accept {F : Frame raw.toTM} (v : Valid (checkpoint raw) (deadline raw) F)
    (bound : ∀ t m, F.state t m → metaAtMost (N raw+1) m)
    (C : RawCircuit) (cost : C.encode.length≤(N raw)^3)
    (p : ∀ t m a u, NativeFits (wires raw) t m a →
      (invariantOfCode (k:=2) raw (wires raw) C t m a u=true ↔ F.rel t m a u)) : Certified raw := by
  refine ⟨C,cost,fun r _ => real_guard v (heads_fit raw) (time_fits raw) ?_ _ r⟩
  intro t m a u e
  rw [p _ _ _ _ e]
  refine ⟨fun g => ⟨?_,g⟩,And.right⟩
  obtain ⟨x,y,z⟩ := bound t m g.1
  exact ⟨by omega,by omega,by omega⟩
end
end KnotRoundTrip.Next.Coast.Native
