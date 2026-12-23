import StretchRate

/-! Sufficient room for the native compiler. n is the SHORT packet
length, L the physical input length. The long scan is charged even
when the short decider uses the entire exponential allowance. -/
namespace KnotRoundTrip.Next.Shore.Stretch
open Complexity Complexity.TM
open PNPBlueprint.FixedAlternation
open scoped Classical
noncomputable section
variable {n m k j b K d : ℕ}

open Complexity.NTM.SingleTape (macroBound)
open PNPBlueprint.ClockDescent.BinaryClock (scan_plus_packet_eventually_quadratic)

theorem short_limit {L T : ℕ} (x : 2*d+2≤L.size)
    (e : n=2*d+2+L.size) (u : T≤allowance n) : T^2≤L := by
  refine (Nat.pow_le_pow_left u 2).trans ?_
  rw [allowance,←Nat.pow_mul]
  exact Nat.lt_size.mp (by omega)

theorem charge {L T : ℕ} (k : ℕ) (x : 2*d+2≤L.size)
    (e : n=2*d+2+L.size) (u : T≤allowance n) :
    nativePackedPrepCost d L L.size+1+nativePackedTailCost L.size n k T ≤
      (100*(k+2))*(L+1)*(L.size+1) := by
  have t := short_limit x e u
  have s : T≤L := by nlinarith
  have m : T*(T+1)≤2*(L+1) := by nlinarith
  let a := (L+1)*(L.size+1)
  have p : L+1≤a := Nat.le_mul_of_pos_right _ (by omega)
  have q : L.size+1≤a := Nat.le_mul_of_pos_left _ (by omega)
  have f : binaryLengthTime L≤2+4*a := by
    apply (binaryLengthTime_le L).trans
    unfold a
    nlinarith
  have g : nativePackedPrepCost d L L.size+1+L.size+n+6 ≤ 30*a := by
    unfold nativePackedPrepCost;omega
  have r : packedReplayCost k T ≤ 80*(k+2)*a := by
    have y := Nat.mul_le_mul_left (32*(k+2)) (m.trans (Nat.mul_le_mul_left 2 p))
    rw [packedReplayCost,macroBound]
    nlinarith
  change _≤100*(k+2)*(L+1)*(L.size+1)
  rw [nativePackedTailCost]
  unfold a at g r
  nlinarith

theorem fits (d k b : ℕ) : ∃ l, ∀ L≥l, ∀ T,
    let n := 2*d+2+L.bits.length
    T≤allowance n →
      b≤n ∧ nativePackedPrepCost d L L.bits.length+1+
        nativePackedTailCost L.bits.length n k T≤(L+1)^2 := by
  obtain ⟨l,h⟩ := scan_plus_packet_eventually_quadratic (100*(k+2)) 1
  refine ⟨max l (2^(2*d+2+b)),fun L t T => ?_⟩
  obtain ⟨a,g⟩ := max_le_iff.mp t
  have q := Nat.lt_size.mpr g
  rw [Nat.size_eq_bits_len]
  dsimp only
  intro c
  exact ⟨by omega,(charge k (d:=d) (by omega) rfl c).trans
    ((Nat.le_add_right _ _).trans (h _ a))⟩

end
end KnotRoundTrip.Next.Shore.Stretch
