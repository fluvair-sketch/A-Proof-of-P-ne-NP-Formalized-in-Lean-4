import PNP.Projection
import PNP.PrefixLanguage
import PNP.ClockBridge

/-!
Collapse is used to decide ONE fixed extension language. A polynomial clock
then precedes the formula and prefix. It is not a fresh clock per instance.
-/
namespace PNP.Transfer
open PrefixLanguage (Live Word)
open TriangleSimulation (signature)

structure Reader where
  level : Nat
  decode : List Nat → Bool

def Reader.answers (r : Reader) (x pref : Word) : Bool :=
  r.decode (signature r.level (Complexity.pair x pref))

def Correct (r : Reader) : Prop := ∀ x pref, r.answers x pref = true ↔ Live x pref

/-- The transfer lemma parameterizes, rather than silently assumes, the
one-head compilation. Neither the receiver nor the decoder sees a witness. -/
theorem fixed_reader (sim : ClockBridge.MarkedSweep) (h : Projection.NoNPBoundary) :
    ∃ r : Reader, Correct r := by
  classical
  have hd := Projection.decide_of_no_boundary h PrefixLanguage.mem_NP
  obtain ⟨k,decode,ok⟩ := ClockBridge.captured_of_mem_P_of_sweep sim hd
  refine ⟨⟨k,decode⟩, ?_⟩
  intro x pref
  change decode (signature k (Complexity.pair x pref)) = true ↔ _
  rw [ok, decide_eq_true_eq]
  exact Complexity.mem_pairLang_pair Live x pref

/-- The finite output alphabet can be frozen before the batch is chosen. -/
theorem bounded_observations (r : Reader) :
    ∃ alphabet : List (List Nat), ∀ x p,
      signature r.level (Complexity.pair x p) ∈ alphabet := by
  obtain ⟨alphabet,ha⟩ := TriangleSimulation.signature_finite r.level
  exact ⟨alphabet,fun x p => ha _⟩

end PNP.Transfer
