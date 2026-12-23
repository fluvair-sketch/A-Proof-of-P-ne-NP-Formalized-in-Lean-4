import OwnFinish
import OwnQualify

/-! Pointwise qualification up to a fixed fraction of the exponential
packet clock. The preparation and the residual simulation are both
charged to the original quadratic clock in the padded length. -/
namespace CoastlineQ.Own.Qualify
open Complexity Complexity.TM Complexity.NTM.SingleTape
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
noncomputable section

/-- Long input size n. The source time can be linear in n even though
its input length is only 2*d+2+n.size. -/
theorem scaled_clock (d j : ℕ) :
    ∃ H, ∀ n≥H, ∀ t, 64*(j+2)*t ≤ n →
      nativePackedPrepCost d n n.bits.length + 1 +
        nativePackedTailCost n.bits.length (2*d+2+n.bits.length) j t ≤ (n+1)^2 := by
  let K := 4*d+3*j+28
  obtain ⟨H,limit⟩ :=
    PNPBlueprint.ClockDescent.BinaryClock.scan_plus_packet_eventually_quadratic (2*(10+K)) 1
  refine ⟨H,?_⟩
  intro n big t fast
  let Z := (n+1)*(n.size+1)
  have scan : binaryLengthTime n+n ≤ 7*Z := by
    have h := binaryLengthTime_le n
    unfold Z
    nlinarith
  have b : n.size+1 ≤ Z := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have k : K ≤ K*Z := Nat.le_mul_of_pos_right _ (by omega)
  have init : 2*(binaryLengthTime n+n+3*n.size+K) ≤ (n+1)^2 := by
    have room := limit n big
    rw [Nat.mul_assoc (2*(10+K)) (n+1) (n.size+1)] at room
    change 2*(10+K)*Z + _ ≤ _ at room
    have e : 2*(10+K)*Z = 20*Z + 2*(K*Z) := by ring
    rw [e] at room
    omega
  have short : t≤n := (Nat.le_mul_of_pos_left t (by omega : 0<64*(j+2))).trans fast
  have replay : 2*(32*(j+2)*t*(t+1)) ≤ (n+1)^2 := by
    rw [show 2*(32*(j+2)*t*(t+1))=64*(j+2)*t*(t+1) by ring,pow_two]
    exact Nat.mul_le_mul (fast.trans (Nat.le_succ _)) (Nat.succ_le_succ short)
  have total : nativePackedPrepCost d n n.bits.length + 1 +
        nativePackedTailCost n.bits.length (2*d+2+n.bits.length) j t =
      binaryLengthTime n+n+3*n.size+K+32*(j+2)*t*(t+1) := by
    rw [Nat.size_eq_bits_len]
    unfold nativePackedPrepCost nativePackedTailCost packedReplayCost macroBound K
    ring
  rw [total]
  omega

private theorem price (d j n t : ℕ) (big : 64*(j+2)≤n)
    (fast : t≤2^(2*d+2+n.bits.length-(2*d+3+(64*(j+2)).size))) :
    64*(j+2)*t ≤ n := by
  let c := 64*(j+2)
  change c≤n at big
  rw [Nat.size_eq_bits_len] at fast
  change t ≤ 2^(2*d+2+n.size-(2*d+3+c.size)) at fast
  by_cases short : n.size≤c.size+1
  · rw [show 2*d+2+n.size-(2*d+3+c.size)=0 by omega,pow_zero] at fast
    exact (Nat.mul_le_mul_left c fast).trans (by rw [Nat.mul_one];exact big)
  have high := Nat.mul_le_mul (Nat.lt_size_self c).le fast
  rw [←pow_add,show c.size+(2*d+2+n.size-(2*d+3+c.size))=n.size-1 by omega] at high
  exact high.trans (Nat.lt_size.mp (by omega))

variable {j : ℕ} (A : TM j)

def gap := 2*(encodeDesc (machine A)).length+3+(64*(j+2)).size

theorem near :
    ∃ H, ∀ pad≥H, ∀ t (c : Cfg j A.Q),
      t ≤ 2^((Shore.page A pad).length-gap A) →
      A.reachesIn t (A.initCfg (Shore.page A pad)) c → A.halted c →
      (Shore.page A pad ∈ Shore.Q ↔ c.output.cells 1=Γ.one) → Shore.real A pad := by
  let M := nativePackedCompilerTM A
  let d := (encodeDesc (machine A)).length
  obtain ⟨H,clock⟩ := scaled_clock d j
  refine ⟨max H (64*(j+2)),?_⟩
  intro pad large t c fast path stop bit
  let n := (selfPadded M pad).length
  have big : max H (64*(j+2))≤n := by
    simp only [n,selfPadded,List.length_append,List.length_replicate]
    omega
  have width : (Shore.page A pad).length=2*d+2+n.bits.length := pair_length _ _
  obtain ⟨u,fee,z,run,halt,value,_⟩ :=
    nativePackedCompiler_run A (machine A) (Shore.suffix pad) path stop
  refine ⟨u,z,?_,run,halt,bit.trans value.symm⟩
  change u≤nativePackedPrepCost d n n.bits.length + 1 +
    nativePackedTailCost n.bits.length (Shore.page A pad).length j t at fee
  rw [width] at fast fee
  exact fee.trans (clock n (max_le_iff.mp big).1 t (price d j n t (max_le_iff.mp big).2 fast))

theorem wide :
    ∃ H, ∀ pad≥H, ∀ t (c : Cfg j A.Q),
      t ≤ 2^((Shore.page A pad).length / 128) →
      A.reachesIn t (A.initCfg (Shore.page A pad)) c → A.halted c →
      (Shore.page A pad ∈ Shore.Q ↔ c.output.cells 1=Γ.one) → Shore.real A pad := by
  obtain ⟨H,ok⟩ := near A
  refine ⟨max H (2^(2*gap A)),?_⟩
  intro pad large t c fast
  obtain ⟨p,q⟩ := max_le_iff.mp large
  have n : 2*gap A < (selfPadded (nativePackedCompilerTM A) pad).length.size := by
    apply Nat.lt_size.mpr
    simp only [selfPadded,List.length_append,List.length_replicate]
    omega
  rw [←Nat.size_eq_bits_len] at n
  have len : 2*gap A < (Shore.page A pad).length := by
    rw [Shore.page,selfPacket,pair_length]
    omega
  exact ok pad p t c (fast.trans (Nat.pow_le_pow_right (by decide) (by omega)))

end
end CoastlineQ.Own.Qualify
#print axioms CoastlineQ.Own.Qualify.scaled_clock
#print axioms CoastlineQ.Own.Qualify.near
#print axioms CoastlineQ.Own.Qualify.wide
