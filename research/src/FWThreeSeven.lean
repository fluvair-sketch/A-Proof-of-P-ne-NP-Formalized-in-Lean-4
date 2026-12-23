import FWShoreTen

/-! A concrete sufficient target with no short-code premise.  Seven input
    positions must hit all critical sets of at most 769 equalities. -/
namespace FinalWeave.ShoreGuard
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next
open KnotRoundTrip.Next.Coast.Native (Bits width)
open CoastlineQ CoastlineQ.Own Quant
open ShoreFeature (wires label)
open scoped Classical
noncomputable section
variable {j l : ℕ} {A : TM j} {P : Packet}

def covers769 (P : Packet) (I : List (Fin (width P.w))) :=
  ∀ S, kind P S → S.card≤769 →
    ∃ p∈S, label (wires I) p.1 ≠ label (wires I) p.2

theorem seven_exact (I : List (Fin (width P.w))) (few : I.length≤7) :
    covers769 P I ↔ safe P (joins P (wires I)) := by
  constructor
  · intro hit
    rw [small_groups]
    intro S sub cap
    by_contra fail
    obtain ⟨T,inc,h⟩ := core fail
    have all := inc.trans sub
    have fixed : kind P T := by
      refine ⟨h,fun p m => ?_⟩
      have t := joined.mp (all m)
      exact ⟨t.1,t.2.1⟩
    have out := number_le P (wires I)
    rw [show (wires I).length=I.length by simp [wires]] at out
    have low : number P (wires I) ≤ 128 :=
      out.trans (Nat.pow_le_pow_right (by decide : 0<2) few)
    have n := Finset.card_le_card inc
    obtain ⟨p,m,diff⟩ := hit T fixed (by omega)
    exact diff (joined.mp (all m)).2.2
  intro ok S h _
  by_contra! same
  apply h.1.1
  refine weaken ?_ ok
  intro p m
  exact joined.mpr ⟨(h.2 p m).1,(h.2 p m).2,same p m⟩

theorem seven_code (big : 1024≤(Shore.page A l).length)
    (I : List (Fin (width (Select.packet A l).w))) (few : I.length≤7)
    (hit : covers769 (Select.packet A l) I) :
    ∃ C : RawCircuit, C.WellFormed (width (Select.packet A l).w) ∧
      C.encode.length ≤ (Shore.page A l).length^3 ∧ Crossing.Full (Shore.page A l) C.encode := by
  have fee := ten_positions big I (by omega)
  have ok := (seven_exact I few).mp hit
  let P := Select.packet A l
  let U := completed P (wires I)
  obtain ⟨C,w,len,yes⟩ := produce A l (wires I) U fee.1
    ⟨closed _ _,respects_least _ _,ok⟩
  exact ⟨C,w,len.trans fee.2,yes⟩

end
end FinalWeave.ShoreGuard
#print axioms FinalWeave.ShoreGuard.seven_exact
#print axioms FinalWeave.ShoreGuard.seven_code
