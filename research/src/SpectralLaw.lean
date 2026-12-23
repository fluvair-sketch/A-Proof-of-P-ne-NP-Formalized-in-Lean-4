import WalshStep
import DualTransport
import ReplayBarrier

/-! # Proof obligations for the response-dependent rule

The embedding sends a support atom to an actual new report. An unsupported
atom need not be decoded correctly. The hypothesis may vary with the stage,
but a single family must work on every old same-name pair of that stage.
-/
namespace SpectralLaw
open LivePairs LiveFork PNP GateSelf DescentLaw Overlap WalshStep
open scoped Classical
noncomputable section

/-- One-step criterion, with no semantic test to select an endpoint. -/
theorem move {r : ℕ} {Y Z : Type} (S T : Set Query) (W : Query → Y) (V : Query → Z)
    (A : Query → Set Query) (p : Query → Vec r → ℚ) (label : Vec r → Z)
    (into : ∀ q ∈ S, A q ⊆ T)
    (bridge : ∀ q ∈ S, ∀ y ∈ A q, Nonempty (TransportCert.Bridge q y))
    (normal : ∀ q ∈ S, Dist (p q))
    (legal : ∀ q ∈ S, ∀ v, 0 < p q v → ∃ y ∈ A q, V y = label v)
    (bound : ∀ q ∈ S, ∀ w ∈ S, W q = W w → distance (p q) (p w) < 4) :
    Turn S T W V A := by
  refine ⟨into,?_,?_⟩
  · intro q hq y hy b forced
    obtain ⟨cert⟩ := bridge q hq y hy
    exact cert.forced forced
  · exact certify p label normal legal fun q hq w hw e =>
      below_four (normal q hq) (normal w hw) (bound q hq w hw e)

/-- One may take any fixed list of permissible tautological appendices
instead of a handpicked successor for each sign. -/
theorem pad_safe (S : Set Query) (g : Complexity.SAT.CNF)
    (hg : g.Is3CNF) (taut : ∀ w, Complexity.SAT.CNF.eval w g = true) :
    Payload S (fun q => (q.1 ++ g.encode, q.2)) :=
  fun _ _ _ h => TransportCert.padding_query hg taut h

/-- All experiments refer to the SAME physical source samples, with
multiplicity retained even if some inputs are mapped to the same image. -/
theorem finite_rows {Y Z I : Type} [Fintype I] {S : Set Query}
    {W : Query → Y} {V : Query → Z} {E : Query → Query}
    (law : Law S W V E) (q : I → Query) (inside : ∀ i, q i ∈ S)
    (a : I → ℤ) (ann : ∀ d : Y → ℤ, ∑ i, a i * d (W (q i)) = 0) :
    ∀ d : Z → ℤ, ∑ i, a i * d (V (E (q i))) = 0 :=
  DualTransport.carries (W ∘ q) (V ∘ E ∘ q) (fun i j => law.fibers _ (inside i) _ (inside j)) a ann

theorem if_routed (D : ℕ → Set Query) (A : ℕ → Query → Set Query) (start : ℕ)
    (root : Clash (D 0) (view start))
    (turn : ∀ i, Turn (D i) (D (i+1)) (view (start+i)) (view (start+(i+1))) (A i)) :
    ArithmeticTransfer.SourceTransfer ∧ (∃ z, LiveFork.Switch z ∧ OnePoint.Exceptional z) ∧
      Complexity.P ≠ Complexity.NP := by
  have src := propagate D A start root turn
  exact ⟨src,Orbit.three_closures.mp src,ArithmeticTransfer.separation_of_transfer src⟩

/-- The restricted and complete readings must not be equated. -/
theorem distinction :
    (ArithmeticTransfer.SourceTransfer ↔ Nonempty LevelLaw.Wheel) ∧
    (∀ M : LevelLaw.Wheel, ¬ ReplayBarrier.Uniform M) :=
  ⟨LevelLaw.iff_wheel,ReplayBarrier.not_uniform⟩
end
end SpectralLaw
