import OwnNative
import PNPBlueprint.SingleClockClosedCompiler

/-! Pointwise qualification. A fixed numerical budget supplies a
threshold. Only the particular self-packet at the requested padding
needs a run, a time bound, and agreement with the language. -/
namespace CoastlineQ.Own.Qualify
open Complexity Complexity.TM Complexity.NTM.SingleTape
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open scoped Classical
noncomputable section

variable {U : ℕ → ℕ}

/-- Everything except scanning the padded input. The argument s is
the length of the binary representation of the padded input size. -/
private def cost (d j : ℕ) (U : ℕ → ℕ) (s : ℕ) :=
  2*d+10+s+nativePackedTailCost s (2*d+2+s) j (U (2*d+2+s))

private theorem cost_poly (d j : ℕ) (p : PolyBound U) : PolyBound (cost d j U) := by
  have len := (PolyBound.const (2*d+2)).add PolyBound.id
  have run : PolyBound (fun s => U (2*d+2+s)) := by
    obtain ⟨c,a,h⟩ := p.exists_mul_pow_bound
    exact ((PolyBound.const c).mul ((len.add (PolyBound.const 1)).pow a)).mono
      (fun s => h (2*d+2+s))
  have macroTime := (PolyBound.const (16*((j+1)+1))).mul (run.add (PolyBound.const 1))
  have replay := (((PolyBound.const 2).mul (run.mul macroTime)).add
    (PolyBound.const (3*j))).add (PolyBound.const 10)
  exact ((PolyBound.const (2*d+10)).add PolyBound.id).add
    (((PolyBound.id.add len).add (PolyBound.const 6)).add replay)

/-- The numerical domination is uniform over all individual runtimes
under the selected budget. No source computation is used here. -/
theorem clock (d j : ℕ) (p : PolyBound U) :
    ∃ H, ∀ n≥H, ∀ t, t≤U (2*d+2+n.bits.length) →
      nativePackedPrepCost d n n.bits.length + 1 +
        nativePackedTailCost n.bits.length (2*d+2+n.bits.length) j t ≤ (n+1)^2 := by
  obtain ⟨C,e,hC⟩ := (cost_poly d j p).exists_mul_pow_bound
  let K := max 7 C
  obtain ⟨H,hH⟩ := PNPBlueprint.ClockDescent.BinaryClock.scan_plus_packet_eventually_quadratic K e
  refine ⟨H,fun n l t small => ?_⟩
  have scan : binaryLengthTime n+n≤7*(n+1)*(n.size+1) := by
    have h := binaryLengthTime_le n
    nlinarith
  have tail : nativePackedTailCost n.bits.length (2*d+2+n.bits.length) j t ≤
      nativePackedTailCost n.bits.length (2*d+2+n.bits.length) j (U (2*d+2+n.bits.length)) := by
    have m := Nat.mul_le_mul small (macroBound_mono small (k:=j+1))
    unfold nativePackedTailCost packedReplayCost
    omega
  have low : 7*(n+1)*(n.size+1)≤K*(n+1)*(n.size+1) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_left _ _))
  have high : cost d j U n.bits.length≤K*(n.size+1)^e := by
    have eq : n.bits.length=n.size := by rw [Nat.size_eq_bits_len]
    rw [eq]
    exact (hC n.size).trans (Nat.mul_le_mul_right _ (le_max_right _ _))
  apply le_trans _ (hH n l)
  apply le_trans _ (Nat.add_le_add low high)
  unfold nativePackedPrepCost cost
  omega

variable {j : ℕ} (A : TM j)

/-- U is just a comparison function. In particular there is no
assumption that A runs in time U on other strings or even halts. -/
theorem local_bound (p : PolyBound U) :
    ∃ H, ∀ pad≥H, ∀ t (c : Cfg j A.Q),
      t≤U (Shore.page A pad).length →
      A.reachesIn t (A.initCfg (Shore.page A pad)) c → A.halted c →
      (Shore.page A pad ∈ Shore.Q ↔ c.output.cells 1=Γ.one) → Shore.real A pad := by
  let M := nativePackedCompilerTM A
  let d := (encodeDesc (machine A)).length
  obtain ⟨H,limit⟩ := clock d j p
  refine ⟨H,fun pad large t c fast run halt agree => ?_⟩
  let n := (selfPadded M pad).length
  have big : H≤n := by
    simp only [n,selfPadded,List.length_append,List.length_replicate]
    omega
  have width : (Shore.page A pad).length=2*d+2+n.bits.length := pair_length _ _
  obtain ⟨v,time,f,trace,stop,bit,_⟩ :=
    nativePackedCompiler_run A (machine A) (Shore.suffix pad) run halt
  refine ⟨v,f,?_,trace,stop,agree.trans bit.symm⟩
  change v≤nativePackedPrepCost d n n.bits.length + 1 +
    nativePackedTailCost n.bits.length (Shore.page A pad).length j t at time
  rw [width] at fast time
  exact time.trans (limit n big t fast)

theorem local_run :
    ∃ H, ∀ pad≥H, ∀ t (c : Cfg j A.Q),
      t≤(Shore.page A pad).length^2 →
      A.reachesIn t (A.initCfg (Shore.page A pad)) c → A.halted c →
      (Shore.page A pad ∈ Shore.Q ↔ c.output.cells 1=Γ.one) → Shore.real A pad :=
  local_bound A (U:=fun n => n^2) (PolyBound.id.pow 2)

end
end CoastlineQ.Own.Qualify
#print axioms CoastlineQ.Own.Qualify.clock
#print axioms CoastlineQ.Own.Qualify.local_bound
#print axioms CoastlineQ.Own.Qualify.local_run
