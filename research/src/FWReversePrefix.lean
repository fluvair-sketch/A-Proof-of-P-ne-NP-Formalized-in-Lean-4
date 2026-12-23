import FWParityEnd

/-! One unconditional FP compiler for all original prefix queries.
At the compiled word a sound gate with no extra refusal must expose
the original extension truth at the zero ticket. -/
namespace FinalWeave.ReversePrefix
open Complexity BarrierRoundTrip
open Stars (W)
open PNP.PrefixLanguage (Live)
noncomputable section

abbrev Reduction (S : W → W) := ∀ x p, S (pair x p) ∈ Shores.SAT3 ↔ Live x p

theorem reduce : ∃ S∈Complexity.FP, ∀ x p, S (Complexity.pair x p) ∈
    BarrierRoundTrip.Shores.SAT3 ↔ PNP.PrefixLanguage.Live x p := by
  obtain ⟨S,fp,correct⟩ := SAT.ThreeSAT.NPHard_language
    PNP.PrefixLanguage.language PNP.PrefixLanguage.mem_NP
  refine ⟨S,fp,fun x p => ?_⟩
  exact (correct (pair x p)).symm.trans (mem_pairLang_pair Live x p)

variable {g S : W → W} {gate : Three.Gate}

def price (S g : W → W) (gate : Three.Gate) (x p : W) :=
  let u := S (pair x p)
  Plain.price u (g u) (gate u)

theorem price_one (built : ∀ u, Thread.Built u (g u)) (red : Reduction S)
    (safe : ∀ u, Plain.sound u (g u) (gate u)) (x p : W)
    (fee : price S g gate x p=1) :
    Parity.reject S gate (pair x p)=false ↔ Live x p := by
  let u := S (pair x p)
  have hit : Stars.live (g u) (Endgame.root u) ↔ Live x p :=
    (Plain.zero_live (built u)).trans (red x p)
  exact ⟨fun h => hit.mp (safe u _ (Endgame.root_valid u) h),
    fun yes => (Plain.cheapest (built u) _).mp fee _ (Endgame.root_valid u) (hit.mpr yes)⟩

theorem gate_exact (built : ∀ u, Thread.Built u (g u)) (red : Reduction S)
    (safe : ∀ u, Plain.sound u (g u) (gate u)) (x p : W)
    (cheap : price S g gate x p<3) :
    price S g gate x p=1 ∧ (Parity.reject S gate (pair x p)=false ↔ Live x p) := by
  have fee : price S g gate x p=1 := by
    unfold price at cheap ⊢
    dsimp only at cheap ⊢
    rw [Plain.amount (built _)] at cheap ⊢
    omega
  exact ⟨fee,price_one built red safe x p fee⟩

theorem missed (built : ∀ u, Thread.Built u (g u)) (red : Reduction S)
    (safe : ∀ u, Plain.sound u (g u) (gate u)) (x p : W)
    (yes : Live x p) (no : Parity.reject S gate (pair x p)=true) :
    3≤price S g gate x p := by
  by_contra! low
  exact Bool.false_ne_true (((gate_exact built red safe x p low).2.mpr yes).symm.trans no)

end
end FinalWeave.ReversePrefix
#print axioms FinalWeave.ReversePrefix.reduce
#print axioms FinalWeave.ReversePrefix.price_one
#print axioms FinalWeave.ReversePrefix.gate_exact
#print axioms FinalWeave.ReversePrefix.missed
