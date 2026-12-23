import Complexitylib.Classes.PH
import Complexitylib.Classes.NP.Verifier
import Complexitylib.Classes.P.Unary
import Complexitylib.Classes.P.Bridge
import Complexitylib.Classes.P.Verdict
import Complexitylib.Classes.P.Cobham.Internal
import Complexitylib.SAT.ThreeSAT.Completeness

/-! Connect the certificate levels of the pinned PH library with its
machine classes. The proof uses exact 3SAT completeness in one direction.
All results concern ordinary machines, without an additional oracle. -/
namespace BarrierRoundTrip
open Complexity
open scoped Classical

theorem exists_bound (p : Polynomial ℕ) {L : Language} (hp : L ∈ P) :
    polyExistsLang p L ∈ NP := by
  let cut : Language := {z | z ∈ L ∧ (pairSnd z).length ≤ p.eval (pairFst z).length}
  have test : FPPred (fun z => z ∈ L) := exists_decisionFn_of_mem_P hp
  have len := FPPred.le (UnaryFn.length pairSnd_mem_FP)
    (UnaryFn.length (polyRulerFn_mem_FP p pairFst_mem_FP))
  have inP : cut ∈ P := FPPred.mem_P (test.and (len.of_iff (fun z => by
    rw [polyRuler_length])))
  apply mem_NP_of_poly_witness p inP
  · intro x y h
    simpa only [pairFst_pair,pairSnd_pair] using h.2
  · intro x
    simp only [mem_polyExistsLang,cut,Set.mem_ofPred_eq,pairFst_pair,pairSnd_pair,and_comm]

/-- The old PH module leaves this match with the machine definition open. -/
theorem sigma_one : SigmaP 1 = NP := by
  rw [SigmaP_one]
  apply Set.Subset.antisymm
  · rintro L ⟨p,T,t,rfl⟩
    exact exists_bound p t
  · intro L hL
    obtain ⟨f,fp,eq⟩ := SAT.ThreeSAT.NPHard_language L hL
    obtain ⟨p,bound⟩ := Cobham.output_length_poly_of_mem_FP fp
    let g := fun z => pair (f (pairFst z)) (pairSnd z)
    have read : g ∈ FP := mem_FP_pair (mem_FP_comp pairFst_mem_FP fp) pairSnd_mem_FP
    refine ⟨p+1, g ⁻¹' pairLang SAT.ThreeSAT.Witness,
      mem_P_preimage read SAT.ThreeSAT.pairLang_witness_mem_P, ?_⟩
    ext x
    rw [eq x, SAT.ThreeSAT.mem_language_iff_witness]
    simp only [mem_polyExistsLang,Set.mem_preimage,g,pairFst_pair,pairSnd_pair,
      mem_pairLang_pair,Polynomial.eval_add,Polynomial.eval_one]
    constructor
    · rintro ⟨w,hw⟩
      exact ⟨w,(SAT.ThreeSAT.witness_length_le _ _ hw).trans
        (Nat.add_le_add_right (bound x) 1),hw⟩
    · rintro ⟨w,_,hw⟩
      exact ⟨w,hw⟩

theorem collapse_levels (equal : P = NP) (n : ℕ) : SigmaP n = P := by
  induction n with
  | zero => exact SigmaP_zero
  | succ n ih =>
    rw [SigmaP_succ,PiP,ih,complClass_P,← SigmaP_one,sigma_one,equal]

theorem collapse_ph (equal : P = NP) : PH = P := by
  refine Set.Subset.antisymm ?_ P_subset_PH
  intro L hL
  obtain ⟨n,hn⟩ := mem_PH_iff.mp hL
  rwa [collapse_levels equal n] at hn

theorem round_trip_iff : SigmaP 2 = P ↔ P = NP := by
  constructor
  · intro h
    have inc := SigmaP_subset_SigmaP_succ 1
    rw [sigma_one,show 1+1=2 by rfl,h] at inc
    exact Set.Subset.antisymm P_subset_NP inc
  · exact fun e => collapse_levels e 2

theorem sigma_two (p q : Polynomial ℕ) {R : Language} (h : R ∈ P) :
    polyExistsLang p (polyForallLang q R) ∈ SigmaP 2 := by
  rw [show 2=1+1 by rfl, SigmaP_succ, PiP_one]
  exact ⟨p,_,⟨q,R,h,rfl⟩,rfl⟩

end BarrierRoundTrip

#print axioms BarrierRoundTrip.sigma_one
#print axioms BarrierRoundTrip.collapse_ph
#print axioms BarrierRoundTrip.round_trip_iff
#print axioms BarrierRoundTrip.sigma_two
