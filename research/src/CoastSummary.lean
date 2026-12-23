import CoastStrategy
import CoastPacket

/-! Exact one-code and failure-row consequences on an ordinary
literal checkpoint. No access to a guessed external theorem is used. -/
namespace KnotRoundTrip.Next.Coast
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open CoastlineQ (Pass Target Original)
open scoped Classical
noncomputable section
variable {k n m : ℕ} {p c r x y z : W} {dom body bad : Language} {q : Polynomial ℕ} {width : W → ℕ}

open CircuitCode Native
theorem negative_sample {raw : TMDesc} (n : 1024≤N raw)
    (h : Negative raw (wires raw) (deadline raw) (checkpoint raw)) :
    Certified raw ∨ ∃ S,
      Native.Boundary raw (wires raw) (deadline raw) (N raw) (checkpoint raw)
        (nativeTrialDecodeState raw) S ∧
      ∃ F : ↥S → RawCircuit, Function.Injective F ∧
      ∀ r, within (wires raw) (N raw) (F r) ∧ ∀ t∈S,
        clears raw (wires raw) (deadline raw) (checkpoint raw)
          (nativeTrialDecodeState raw) (F r) t ↔ t≠r.val := by
  by_cases e : Certified raw
  · exact .inl e
  have v : ¬simultaneous raw (wires raw) (deadline raw) (N raw) (checkpoint raw)
      (nativeTrialDecodeState raw) := by
    rintro ⟨C,u,t⟩
    exact e ⟨C,u.2,fun r l => t r ((words_iff _ _).mpr l)⟩
  obtain ⟨S,b⟩ := minimal h n rfl v
  exact .inr ⟨S,b,facets b⟩

theorem no_small_menu (h : Contract dom body width q) (M : TM k)
    (v : Elevator.Third.Window.monitor M) :
    ∃ R∈FP, uniformRow dom body width R ∧
      ∀ p, ∀ L : Linked dom body width p, ¬Original dom width body p →
      ∀ S : Finset W, S.card≤Native.limit p.length →
      ∃ C, Native.within L.w p.length C ∧
        (∀ r∈S, Native.clears L.raw L.w L.d L.config L.state C r) ∧
        Miss body width p C.encode (R (pair p C.encode)) ∧ R (pair p C.encode)∉S := by
  obtain ⟨R,r,t⟩ := (monitor h M v).2
  exact ⟨R,r,t,fun _ L n S m => avoids L n t S m⟩
end
end KnotRoundTrip.Next.Coast
