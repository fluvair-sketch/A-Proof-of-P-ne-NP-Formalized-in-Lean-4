import QuantEarlyPrintWords
import QuantRaw

/-! A cutoff on the original leading clock field. The same circuit
works for every descriptor and every suffix, including clipped heads
and addresses. Its proof needs representability only for the clock. -/
namespace CoastlineQ.Own.Slice
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next.Coast
open Native (Bits Meta Addr Ink width query)
open Quant Quant.Early
noncomputable section

theorem uniform (w k : ℕ) (small : k < 2^w) :
    ∃ C : RawCircuit, C.WellFormed (width w) ∧ C.length ≤ 3*w+1 ∧
      ∀ (D : TMDesc) (t : ℕ) (m : Meta D.toTM.Q) (a : Addr) (v : Ink), t < 2^w →
        (Binary.observe C (query D w t m a v) = true ↔ t ≤ k) := by
  let f := Words.cmp false 0 (Nat.toBits w k)
  have shape : Groups.legal (width w) f := by
    intro i hi
    have h := Words.shape (show i ∈ (Words.cmp false 0 (Nat.toBits w k)).vars from hi)
    rw [Nat.length_toBits] at h
    unfold width
    omega
  obtain ⟨ok,size,read⟩ := Raw.render _ f (by unfold width; omega) shape
  refine ⟨_,ok,?_,?_⟩
  · rw [size]
    simpa only [Nat.length_toBits] using Words.cost false 0 (Nat.toBits w k)
  intro D t m a v fit
  rw [read _ (Native.fixed _ _ _)]
  have first (tail : Bits) :
      f.eval (Table.atBit (Nat.toBits w t ++ tail)) = true ↔ t ≤ k := by
    simpa only [List.length_nil,List.nil_append,Nat.fromBits_toBits small,
      Nat.fromBits_toBits fit,Bool.false_eq_true,ite_false] using
      Words.eval false [] (Nat.toBits w t) (Nat.toBits w k) tail (by simp [Nat.length_toBits])
  simp only [Native.format,Native.typedInvHeader,List.append_assoc]
  exact first _

theorem cutoff (D : TMDesc) (w k : ℕ) (small : k < 2^w) :
    ∃ C : RawCircuit, C.WellFormed (width w) ∧ C.length ≤ 3*(w+1) ∧
      ∀ (t : ℕ) (m : Meta D.toTM.Q) (a : Addr) (v : Ink), t < 2^w →
        (Binary.observe C (query D w t m a v) = true ↔ t ≤ k) := by
  obtain ⟨C,ok,cost,eval⟩ := uniform w k small
  exact ⟨C,ok,cost.trans (by omega),eval D⟩

end
end CoastlineQ.Own.Slice
#print axioms CoastlineQ.Own.Slice.uniform
#print axioms CoastlineQ.Own.Slice.cutoff
