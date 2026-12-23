import OwnSlicePrefix
import OwnSharp

/-! Bill a clipped physical guard at any one of a quadratic number
of times in the source prefix. The time cutoff is not an extra input
to the original verifier. -/
namespace CoastlineQ.Own.Slice
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next.Coast.Native
open Quant
open scoped Classical
noncomputable section

variable {j t u p r : ℕ} (A : TM j) (x : Qualified A)

structure EndAt (r R : ℕ) (f : Cfg 1 (machine A).toTM.Q) (C : RawCircuit) : Prop where
  path : (machine A).toTM.reachesIn r (packet A x).cfg f
  live : f.state≠(machine A).toTM.qhalt
  small : Motion.radius (machine A).toTM (packet A x).cfg r R
  wf : C.WellFormed (width (packet A x).w)
  exactRead : ∀ i m a v, NativeFits (packet A x).w i m a →
    (inv (packet A x) C i m a v=true ↔
      (Motion.test (Physical.model A) (packet A x).cfg r R).rel i m a v)

theorem clip {cf : Cfg j A.Q} (rep : Motion.Repeats (Physical.model A).predict u p)
    (start : u≤length A x)
    (run : A.reachesIn t (A.initCfg ((family A).packet x)) cf) (pos : 0<t) (h : r≤t^2) :
    ∃ (R : ℕ) (f : Cfg 1 (machine A).toTM.Q) (C : RawCircuit), EndAt A x r R f C ∧
      C.encode.length≤(Plain.price A u p*(length A x+t+1))^2 := by
  obtain ⟨d,path,live,count,small⟩ := any_prefix A x run pos r h
  obtain ⟨hit,_,room⟩ := Physical.precise A x path small (Charge.pos ..)
  let n := length A x
  let w := (packet A x).w
  let b := Plain.half j n t w
  have l : b≤w := min_le_left _ _
  obtain ⟨_,lo,hi,_⟩ := prefix_run A x run pos
  have bound : r≤Charge.steps j n t := h.trans (lo.trans hi)
  obtain ⟨time,head,deep,size⟩ := Plain.time_fits (j:=j) (t:=t) (Size.clock A x) bound hit
  obtain ⟨C,wf,c,read⟩ := Plain.compile (P:=packet A x) (F:=Physical.model A)
    rep path (Physical.marked A x) room (Own.legal A x).1.fit hit head l time (start.trans deep.le)
  have bill := Plain.invoice (j:=j) (n:=n) (t:=t) (k:=Plain.scaleCost (machine A) u p)
    (Size.clock A x) size (min_le_left (Charge.span j n t) (2^w-1)) count c
  exact ⟨_,d,C,⟨path,live,room,wf,read⟩,(RawCircuit.encode_length_le _ _ C rfl wf.2).trans bill⟩

def fuel (K n : ℕ) := Size.width n/(4*K)

theorem funds {K n : ℕ} (pos : 0<K) (big : (8*K)^2≤n) :
    0<fuel K n ∧ (K*(n+fuel K n+1))^2≤n^3 ∧ n^3≤(16*K)^2*(fuel K n)^2 := by
  have ample : 8*K≤Nat.sqrt n := Nat.le_sqrt.mpr (by simpa only [pow_two] using big)
  have f : 0<n := lt_of_lt_of_le (by positivity) big
  have a : 8*K*n≤Size.width n := by
    rw [Nat.mul_comm (8*K) n]
    exact Nat.mul_le_mul_left _ ample
  have enough : 4*K≤Size.width n := by
    have e := Nat.le_mul_of_pos_right (8*K) f
    omega
  have rate : 0<4*K := by omega
  have can : 0<fuel K n := (Nat.le_div_iff_mul_le rate).mpr (by simpa)
  have small : K*(n+fuel K n+1)≤Size.width n := by
    have u : 4*(K*fuel K n)≤Size.width n := by
      rw [←Nat.mul_assoc,Nat.mul_comm]
      exact Nat.div_mul_le_self ..
    have d : K≤K*n := Nat.le_mul_of_pos_right K f
    rw [Nat.mul_assoc 8] at a
    rw [Nat.mul_add,Nat.mul_add,Nat.mul_one]
    omega
  refine ⟨can,(Nat.pow_le_pow_left small 2).trans (Size.square n),?_⟩
  have div : Size.width n<(fuel K n+1)*(4*K) :=
    (Nat.div_lt_iff_lt_mul rate).mp (Nat.lt_succ_self _)
  have wide : Size.width n≤8*K*fuel K n :=
    div.le.trans ((Nat.mul_le_mul_right (4*K) (show fuel K n+1≤2*fuel K n by omega)).trans_eq
      (by ring))
  have a : Nat.sqrt n+1≤2*Nat.sqrt n := by omega
  have sqrt : n≤(2*Nat.sqrt n)^2 := by
    have g : n<(2*Nat.sqrt n)*(2*Nat.sqrt n) := Nat.sqrt_lt.mp a
    rw [pow_two]
    exact g.le
  rw [←mul_pow]
  calc
    n^3 = n^2*n := by ring
    _ ≤ n^2*(2*Nat.sqrt n)^2 := Nat.mul_le_mul_left _ sqrt
    _ = (2*Size.width n)^2 := by unfold Size.width;ring
    _ ≤ (2*(8*K*fuel K n))^2 := Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 wide) 2
    _ = (16*K*fuel K n)^2 := by ring

end
end CoastlineQ.Own.Slice
#print axioms CoastlineQ.Own.Slice.clip
#print axioms CoastlineQ.Own.Slice.funds
