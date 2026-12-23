import FWShoreNative
import ShoreBoundary

/-! Prior to identifying any observation classes, the exact trace
    predicate already closes every native row and excludes every banned
    word. Its existence says nothing about a short representation. -/
namespace FinalWeave.ShoreGuard
open Complexity Complexity.TM
open KnotRoundTrip.Next Coast.Native
open CoastlineQ CoastlineQ.Own Quant
open scoped Classical
noncomputable section

def traceSet (P : Packet) : Set Bits :=
  {z | snapshot P.D P.w P.cfg z = true}

theorem start_negative (P : Packet) (h : Negative P.D P.w P.d P.cfg) :
    FullStable P (traceSet P) ∧ Disjoint (traceSet P) (banned P) := by
  have e : Backward.view P (traceSet P) = applyAt P.D P.w (snapshot P.D P.w P.cfg) := by
    funext t m a v
    exact Bool.eq_iff_iff.mpr (Backward.see P (traceSet P) t m a v)
  rw [←check_rows,e]
  exact fun r _ => Coast.Native.reference h P.state r

variable {k : ℕ} {A : TM k} {l : ℕ}

theorem start (own : Shore.real A l) :
    ∃ U : Set Bits, FullStable (Select.packet A l) U ∧
      Disjoint U (banned (Select.packet A l)) :=
  ⟨_,start_negative (Select.packet A l) (Shore.negative own)⟩

theorem start_cofinal {T : ℕ → ℕ} {a : ℕ} (run : A.DecidesInTime Shore.Q T)
    (speed : BigO T (·^a)) :
    ∃ H, ∀ l ≥ H, Shore.real A l ∧ 1024 ≤ (Shore.page A l).length ∧
      ∃ U : Set Bits, FullStable (Select.packet A l) U ∧
        Disjoint U (banned (Select.packet A l)) := by
  obtain ⟨H,large⟩ := Shore.cofinal run speed
  exact ⟨H,fun l hl => ⟨(large l hl).1,(large l hl).2,start (large l hl).1⟩⟩

end
end FinalWeave.ShoreGuard
#print axioms FinalWeave.ShoreGuard.start_negative
#print axioms FinalWeave.ShoreGuard.start
#print axioms FinalWeave.ShoreGuard.start_cofinal
