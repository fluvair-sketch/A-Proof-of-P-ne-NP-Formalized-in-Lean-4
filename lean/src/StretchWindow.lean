import StretchTail

/-! The short input clock which forces diagonal disagreement.
The padding length can be chosen so the SHORT word has any
given sufficiently large bit length, not only sporadic lengths. -/
namespace KnotRoundTrip.Next.Shore.Stretch
open Complexity Complexity.TM
open PNPBlueprint.FixedAlternation
open scoped Classical
noncomputable section
variable {n m k j b K d : ℕ}

open PNPBlueprint.FixedAlternation.NativeSafety (fixedNativeDesc)
open Complexity.CircuitCode
open Coast.Native (Bits Negative within)
open CoastlineQ.QuantOrigin (Key)
open CoastlineQ.Quant
open Verdict (pack rule cutoff probe)
variable {D : TM k} {P : Packet} {pad L : ℕ} {i : Key P.D.toTM} {C : RawCircuit}

open Complexity.NTM.SingleTape (macroBound)

def window (K n : ℕ) := rise (3*K) n
def factor (k n : ℕ) := 2*n+100*(k+2)
theorem cubed (K n : ℕ) : (window K n)^3≤rise K n := by
  rw [window,rise,rise,←Nat.pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  by_cases h : K=0
  · simp [h]
  rw [Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero h),Nat.mul_assoc]
  exact Nat.div_mul_le_self _ _
theorem overhead (k n t b : ℕ) (z : 1≤b) (l : t≤b) :
    tail k n t≤factor k n*b^2 := by
  have v : t*(t+1)≤2*b^2 := by nlinarith
  have q := Nat.mul_le_mul_left (32*(k+2)) v
  have big : 1≤b^2 := by nlinarith
  have x := Nat.mul_le_mul_left (2*n+3*k+17) big
  rw [factor,tail,nativePackedTailCost,packedReplayCost,macroBound]
  nlinarith

def ample (K k n : ℕ) :=
  1≤n ∧ 128000000*n^2≤extent K n ∧ factor k n≤window K n

theorem eventually (p : 0<K) (k : ℕ) : ∃ n₀, ∀ n≥n₀, ample K k n := by
  obtain ⟨a,x⟩ := dominates p ((PolyBound.const 128000000).mul (PolyBound.id.pow 2))
  obtain ⟨b,y⟩ := dominates (show 0<3*K by omega)
    (((PolyBound.const 2).mul PolyBound.id).add (PolyBound.const (100*(k+2))))
  refine ⟨max a b+1,fun n l => ⟨by omega,?_,y n (by omega)⟩⟩
  exact (x n (by omega)).trans (by unfold extent;omega)

theorem short (a : ample K k n) {t : ℕ} (u : t≤window K n) :
    tail k n t≤extent K n := by
  have g : 1≤window K n := Nat.two_pow_pos _
  have q := Nat.mul_le_mul_right (window K n^2) a.2.2
  refine (overhead k n t _ g u).trans (q.trans ?_)
  rw [Nat.mul_comm,←Nat.pow_succ]
  exact (cubed K n).trans (by unfold extent;omega)

theorem layers (D : TM k) : ∃ c, ∀ n≥c, ∃ pad, (page D pad).length=n := by
  let d := (selfDesc (nativePackedCompilerTM D)).length
  refine ⟨3*d+3,fun n l => ?_⟩
  let s := n-(2*d+3)
  have a : d≤2^s := le_trans (by unfold s;omega : d≤s) Nat.lt_two_pow_self.le
  let pad := 2^s-d
  have u : (selfPadded (nativePackedCompilerTM D) pad).length=2^s := by
    rw [selfPadded,List.length_append,List.length_replicate]
    exact Nat.add_sub_of_le a
  refine ⟨pad,?_⟩
  rw [page,selfPacket,pair_length,u,Nat.size_eq_bits_len,Nat.size_pow]
  change 2*d+2+(s+1)=n
  unfold s;omega

end
end KnotRoundTrip.Next.Shore.Stretch
