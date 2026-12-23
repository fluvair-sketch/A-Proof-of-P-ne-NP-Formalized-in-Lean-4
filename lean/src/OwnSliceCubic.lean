import OwnSlicePrice

/-! No global time assumption on the short machine. If it stops
before the requested prefix, its entire guard already fits the
original cube, contradicting qualification of this very page. -/
namespace CoastlineQ.Own.Slice
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open Coast.Native (Bits width)
open Quant
open scoped Classical
noncomputable section

variable {j t r : ℕ} (A : TM j) (x : Qualified A)

theorem extend {c : Cfg j A.Q}
    (live : ∀ i < t, ∀ z, A.reachesIn i c z → z.state≠A.qhalt) :
    ∃ z, A.reachesIn t c z := by
  induction t with
  | zero => exact ⟨_,.zero⟩
  | succ t ih =>
    obtain ⟨y,steps⟩ := ih (fun i h => live i (Nat.lt_succ_of_lt h))
    have go := live t (Nat.lt_succ_self _) y steps
    have move : ∃ z, A.step y=some z := by rw [TM.step,ite_eq_right go];exact ⟨_,rfl⟩
    obtain ⟨z,m⟩ := move
    exact ⟨z,A.reachesIn_trans steps (show A.reachesIn 1 y z from .step m .zero)⟩

theorem initial_run {u p : ℕ} (active : A.qstart≠A.qhalt)
    (rep : Motion.Repeats (Physical.model A).predict u p) (start : u≤length A x)
    (pay : (Plain.price A u p*(length A x+t+1))^2≤(length A x)^3) :
    ∃ cf, A.reachesIn t (A.initCfg ((family A).packet x)) cf := by
  apply extend
  intro i l z run halt
  obtain ⟨C,w,b,pass⟩ := Plain.actual A x active rep start run halt
  have low : C.encode.length≤(length A x)^3 :=
    b.trans ((Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (show length A x+i+1≤length A x+t+1 by omega))
      2).trans pay)
  exact no_guard A x ⟨C,⟨w,low⟩,pass⟩

def original (C : RawCircuit) :=
  C.WellFormed (width (packet A x).w) ∧ C.encode.length≤(length A x)^3

def prefixCodes (H : ℕ) :=
  ∀ r≤H, ∃ (R : ℕ) (f : Cfg 1 (machine A).toTM.Q) (C : RawCircuit),
    EndAt A x r R f C ∧ original A x C

theorem cubic (active : A.qstart≠A.qhalt) :
    ∃ K N, 0<K ∧ ∀ x : Qualified A, N≤length A x →
      ∃ H, (length A x)^3≤K*H ∧ prefixCodes A x H := by
  obtain ⟨u,p,rep⟩ := Motion.eventual (Physical.model A).predict
  let B := Plain.price A u p
  have pos : 0<B := by unfold B Plain.price Plain.coeff;positivity
  refine ⟨(16*B)^2,max u ((8*B)^2),by positivity,fun x g => ?_⟩
  obtain ⟨start,large⟩ := max_le_iff.mp g
  obtain ⟨a,b,h⟩ := funds pos large
  obtain ⟨f,run⟩ := initial_run A x active rep start b
  refine ⟨(fuel B (length A x))^2,h,fun r l => ?_⟩
  obtain ⟨R,y,C,e,fee⟩ := clip A x rep start run a l
  exact ⟨R,y,C,e,e.wf,fee.trans b⟩

end
end CoastlineQ.Own.Slice
#print axioms CoastlineQ.Own.Slice.initial_run
#print axioms CoastlineQ.Own.Slice.cubic
