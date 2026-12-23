import PivotFinal

/-! Uniform choice from the middle, independent of the horizon. -/
namespace KnotRoundTrip.Next.Shore.Pivot
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open Coast.Native
open CoastlineQ.Quant
open CoastlineQ.Quant.Tickets (two)
open CoastlineQ.NativeJoin (prior_at heads_available Old heads letters)
open Verdict (pack rule)
open PNPBlueprint.FixedAlternation.NativeSafety (uniformCompactDomain_own fixedNativeDesc)
open scoped Classical
noncomputable section
variable {k pad j t H : ℕ} {D : TM k} {P : Packet} {r y c : Bits}
  {m : Meta P.D.toTM.Q} {a : Addr} {v : Old} {C : RawCircuit}

def chosen (D : TM k) (F G : Bits → Bits) (pad H : ℕ) :=
  let p := page D pad
  real D pad ∧ Elevator.Middle.asks (inlet p) ∧
    ∀ U, rows p U → full D pad H (F (inlet p)) (G (inlet p)) U

theorem from_middle (eq : Complexity.P=NP) (D : TM k) :
    ∃ F∈FP, ∃ G∈FP, ∀ (V : ℕ → ℕ) (d : ℕ), D.DecidesInTime Q V → BigO V (·^d) →
      ∀ (α : ℝ), α<3/2 → ∀ (T : ℕ → ℕ), Slim.Time T α →
      ∃ b, ∀ pad≥b, chosen D F G pad (T (page D pad).length) := by
  obtain ⟨F,f,G,g,y⟩ := public_board eq D
  refine ⟨F,f,G,g,?_⟩
  intro V d dec clock α pos T bound
  obtain ⟨b,u⟩ := cofinal dec clock
  obtain ⟨n,l⟩ := Cut.eventually_paid (fixedNativeDesc D) (Slim.integer_bound pos bound)
  refine ⟨max b (2^n),fun pad e => ?_⟩
  obtain ⟨a,q⟩ := max_le_iff.mp e
  obtain ⟨h,s⟩ := u pad a
  have w := Cut.window_ok h (l _ (Stretch.grows D _ _ q))
  obtain ⟨ok,j⟩ := y pad h
  exact ⟨h,ok,fun _ v => fill h s w j v⟩

end
end KnotRoundTrip.Next.Shore.Pivot
