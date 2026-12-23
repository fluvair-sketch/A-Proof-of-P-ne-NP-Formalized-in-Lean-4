import RepeatCost
import RepeatExtract

/-! Even a prediction need not itself be a correct ticket.
No oracle calls or program-behavior assumptions are made at
verification time. The repetition schedule is fixed before x. -/
namespace KnotRoundTrip.Next.Shore.Apex.Single.Repeat
open Complexity Complexity.SAT BarrierRoundTrip
open TapeCuts (skip)
open scoped Classical
noncomputable section
variable {s t b d : Bool} {a u v : TotalAssignment} {z w x y : Bits} {i j n m k r : ℕ}
  {φ ψ : CNF} {R V : Bits → Bits} {T W B : Bits → ℕ}

def close (k C : ℕ) (z w y : Bits) :=
  ∃ S : Finset ℕ, S.card^(k+1)≤C*z.length^k ∧
    ∀ i, Assignment.get w i≠Assignment.get y i → i∈S
def predicts (k C L : ℕ) (R : Bits → Bits) :=
  ∀ z : Bits, L≤z.length → Overall.clean z → Tandem.test z →
    ∃ y, target z false y ∧ close k C z (R z) y
def attempt (T : Bits → ℕ) (R : Bits → Bits) (x : Bits) :=
  answer (T x) x (R (packet (T x) x))
variable {C L : ℕ}

theorem achieved (h : predicts k C L R) (g : x∈SAT.language) :
    ThreeSAT.Witness (ThreeSAT.reduction x) (attempt (times k C L) R x) := by
  have p := meaning (times k C L x) x
  obtain ⟨w,q,S,b,e⟩ := h _ (big _ _ _ x) p.1 (p.2.2.2.2.mpr g)
  exact obtained q ⟨S,majority b,e⟩

theorem decisive (h : predicts k C L R) (x : Bits) :
    x∈SAT.language ↔ pair (ThreeSAT.reduction x) (attempt (times k C L) R x)
      ∈pairLang ThreeSAT.Witness := by
  rw [mem_pairLang_pair]
  refine ⟨achieved h,fun u => ?_⟩
  rw [ThreeSAT.mem_language_iff_reduction_mem,ThreeSAT.mem_language_iff_witness]
  exact ⟨_,u⟩

theorem must (r : R∈FP) (h : predicts k C L R) : P=NP := by
  have a : attempt (times k C L) R∈FP := answer_fp (budget _ _ _) r
  have u : SAT.language ≤ₚ pairLang ThreeSAT.Witness :=
    ⟨_,mem_FP_pair ThreeSAT.reduction_mem_FP a,decisive h⟩
  exact SAT.NPHard_language.P_eq_NP_of_mem_P (u.mem_P ThreeSAT.pairLang_witness_mem_P)

theorem possible (f : P=NP) : ∃ R∈FP, ∀ k C L, predicts k C L R := by
  obtain ⟨R,v,h⟩ := produce f
  exact ⟨R,v,fun k C L z _ p t => ⟨_,h z p t,∅,by simp,fun i g => (g rfl).elim⟩⟩

theorem equivalent (k C L : ℕ) :
    (∃ R∈FP, predicts k C L R) ↔ P=NP := by
  refine ⟨fun ⟨_,r,t⟩ => must r t,fun f => ?_⟩
  obtain ⟨R,v,h⟩ := possible f
  exact ⟨R,v,h _ _ _⟩

theorem divergent : P≠NP ↔ ∀ R∈FP, ∀ k C L : ℕ,
    ∃ z : Bits, L≤z.length ∧ Overall.clean z ∧ Tandem.test z ∧
      ∀ y, target z false y → ¬close k C z (R z) y := by
  constructor
  · intro ne R r k C L
    have bad : ¬predicts k C L R := fun h => ne (must r h)
    unfold predicts at bad;push Not at bad
    exact bad
  intro v e
  obtain ⟨R,f,q⟩ := possible e
  obtain ⟨z,w,t,j,o⟩ := v R f 0 0 0
  obtain ⟨y,p,d⟩ := q _ _ _ _ w t j
  exact o y p d

end
end KnotRoundTrip.Next.Shore.Apex.Single.Repeat
