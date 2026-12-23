import StretchTape
import ShoreLink

/-! The reference composition bound uses an upper bound on time as
a stand-in for the first output length. Before an exponential call
we keep the actual printed length. The following proof is adapted
from Complexitylib/Models/TuringMachine/Composition/Internal.lean
by Samuel Schlesinger (2026), Apache 2.0, using public lemmas. -/
namespace KnotRoundTrip.Next.Shore.Stretch
open Complexity Complexity.TM
open PNPBlueprint.FixedAlternation
open scoped Classical
noncomputable section
variable {n m k j b K d : ℕ}

variable {nf ng : ℕ}
theorem precise_composition
    {tmF : TM nf} {tmG : TM ng}
    {f g : List Bool → List Bool} {TF TG : ℕ → ℕ}
    (hF : tmF.ComputesInTime f TF)
    (hG : tmG.ComputesInTime g TG)
    {L : ℕ → ℕ} (len : ∀ x, (f x).length=L x.length) :
    (compositionTM tmF tmG).ComputesInTime (g ∘ f)
      (fun n => 4 * TF n + 11 + TG (L n)) := by
  intro x
  obtain ⟨C, t, ht, hreachF, hhaltF, hrawOutput, hrawHead,
      hvirtual, hscratch, hinputInv, hinputHead, hworkBoundary,
      houtputParked⟩ :=
    compositionFirstTM_boundary_internal tmF ng hF x
  let boundaryInput := transitionInput C.input
  let boundaryWork : Fin (compositionTapeCount nf ng) → Tape :=
    fun i => transitionTape (C.work i)
  let boundaryOutput := transitionTape C.output
  have htail := compositionTailTM_hoareTime_internal (nf := nf)
    tmG hG (f x) (TF x.length + 1)
  obtain ⟨D, u, hu, hreachTail, hhaltTail, houtTail⟩ :=
    htail boundaryInput boundaryWork boundaryOutput (by
      refine ⟨hrawOutput, (hworkBoundary _).1, ?_, hvirtual, hscratch,
        houtputParked, hinputInv, hinputHead, ?_⟩
      · dsimp only [boundaryWork]
        omega
      · intro i
        exact hworkBoundary (compositionPrefixIdx nf ng i))
  let first := compositionFirstTM tmF ng
  let tail := compositionTailTM nf ng tmG
  let final := phase2Wrap first tail D
  refine ⟨final, t + 1 + u, ?_, ?_, ?_, ?_⟩
  · have hlength : (f x).length ≤ TF x.length := hF.output_length_le x
    have hgBound := congrArg TG (len x)
    have hu' : u ≤ TF x.length + 1 + 2 * (f x).length + 9 + TG (f x).length := by
      omega
    change t + 1 + u ≤ 4 * TF x.length + 11 + TG (L x.length)
    omega
  · have hreach := seqTM_reachesIn_of_reachesIn first tail
      hreachF hhaltF hreachTail
    simp [compositionTM, first, tail, final]
    exact hreach
  · show (compositionTM tmF tmG).halted final
    simpa [compositionTM, first, tail, final] using
      (phase2Wrap_halted_iff first tail D).2 hhaltTail
  · simpa [final, phase2Wrap, Function.comp_apply] using houtTail


def crop (K : ℕ) (x : Word) := x.take (x.length/K)
def enlarge (K : ℕ) (x : Word) := pair (noise (crop K x)) x
def rise (K n : ℕ) := 2^(n/K)
def extent (K n : ℕ) := n+2+4*rise K n

theorem crop_len (K : ℕ) (x : Word) : (crop K x).length=x.length/K :=
  (List.length_take ..).trans (Nat.min_eq_left (Nat.div_le_self _ _))
theorem volume (K : ℕ) (x : Word) : (enlarge K x).length=extent K x.length := by
  rw [enlarge,pair_length,noise,List.length_replicate,crop_len,extent,rise];omega
theorem crop_cost (K : ℕ) : crop K∈FP :=
  take_mem_FP id_mem_FP ((UnaryFn.length id_mem_FP).div (UnaryFn.const K))

def cost (K : ℕ) (U : ℕ → ℕ) :=
  pairWithInputTime (fun n => 4*U n+11+span (n/K))

theorem padding (K : ℕ) :
    ∃ (j : ℕ) (M : TM j) (U : ℕ → ℕ), PolyBound U ∧ M.ComputesInTime (enlarge K) (cost K U) := by
  obtain ⟨d,j,M,U,e,t⟩ := crop_cost K
  obtain ⟨p,h⟩ := Complexity.BigO.pow_polynomial_bound t
  have p := precise_composition (L:=fun n => n/K) e executes (crop_len K)
  exact ⟨_,_,U,⟨_,h⟩,pairWithInputTM_computesInTime p⟩

end
end KnotRoundTrip.Next.Shore.Stretch
