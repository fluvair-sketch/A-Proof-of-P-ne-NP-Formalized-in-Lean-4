import HierarchyCollapse
import Complexitylib.Classes.NP.CoNP

/-! Separating the observation index from the class index.
The second existential projection of an NP language is still in NP.
The nested length bound includes the self-delimiting first pair. -/
namespace BarrierRoundTrip.CoLevel
open Complexity Polynomial
open scoped Classical

abbrev W := List Bool

noncomputable def budget (p q : Polynomial ℕ) :=
  C 2 * p + C 2 + q.comp (C 2 * X + C 2 + p)

theorem enough {p q : Polynomial ℕ} {x a b : W} (ha : a.length ≤ p.eval x.length)
    (hb : b.length ≤ q.eval (pair x a).length) :
    (pair a b).length ≤ (budget p q).eval x.length := by
  have mon := polynomial_eval_mono_nat q
    (show (pair x a).length ≤ 2*x.length + 2 + p.eval x.length by rw [pair_length]; omega)
  change q.eval (pair x a).length ≤ q.eval (2*x.length + 2 + p.eval x.length) at mon
  simp only [budget,eval_add,eval_mul,eval_C,eval_comp,eval_X,pair_length] at *
  omega

private theorem length_test (p : Polynomial ℕ) {x a : W → W} (hx : x ∈ FP) (ha : a ∈ FP) :
    FPPred (fun z => (a z).length ≤ p.eval (x z).length) :=
  (FPPred.le (UnaryFn.length ha) (UnaryFn.length (polyRulerFn_mem_FP p hx))).of_iff
    fun _ => by rw [polyRuler_length]

theorem flatten (p q : Polynomial ℕ) {R : Language} (h : R ∈ P) :
    polyExistsLang p (polyExistsLang q R) ∈ NP := by
  let x := pairFst
  let a := fun z => pairFst (pairSnd z)
  let b := fun z => pairSnd (pairSnd z)
  let u := fun z => pair (x z) (a z)
  let V : Language := {z | (a z).length ≤ p.eval (x z).length ∧
    (b z).length ≤ q.eval (u z).length ∧ pair (u z) (b z) ∈ R}
  have ha : a ∈ FP := mem_FP_comp pairSnd_mem_FP pairFst_mem_FP
  have hb : b ∈ FP := mem_FP_comp pairSnd_mem_FP pairSnd_mem_FP
  have hu : u ∈ FP := mem_FP_pair pairFst_mem_FP ha
  have test : FPPred (fun z => z ∈ R) := exists_decisionFn_of_mem_P h
  have small : V ∈ P := FPPred.mem_P ((length_test p pairFst_mem_FP ha).and
    ((length_test q hu hb).and (test.comp (mem_FP_pair hu hb))))
  have eq : polyExistsLang p (polyExistsLang q R) = polyExistsLang (budget p q) V := by
    ext t
    constructor
    · rintro ⟨i,hi,j,hj,ok⟩
      refine ⟨pair i j,enough hi hj,?_⟩
      simp only [V,Set.mem_ofPred_eq,u,x,a,b,pairFst_pair,pairSnd_pair]
      exact ⟨hi,hj,ok⟩
    · rintro ⟨z,_,ok⟩
      simp only [V,Set.mem_ofPred_eq,u,x,a,b,pairFst_pair,pairSnd_pair] at ok
      exact ⟨_,ok.1,_,ok.2⟩
  rw [eq]
  exact exists_bound _ small

theorem projection : polyExistsClass NP = NP := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro L ⟨p,S,h,rfl⟩
    rw [← sigma_one,SigmaP_one] at h
    obtain ⟨q,R,hr,rfl⟩ := h
    exact flatten p q hr
  · have sub := polyExistsClass_mono P_subset_NP
    rwa [← SigmaP_one,sigma_one] at sub

theorem pi_one : PiP 1 = coNP := by rw [PiP,sigma_one];rfl

theorem side : coNP ⊆ SigmaP 2 := by
  intro L h
  rw [show 2=1+1 by rfl,SigmaP_succ,pi_one]
  have lifted : pairFst ⁻¹' L ∈ coNP := by
    exact mem_complClass.mpr (mem_NP_preimage pairFst_mem_FP (mem_complClass.mp h))
  refine ⟨0,_,lifted,?_⟩
  ext x
  constructor
  · intro hx
    exact ⟨[],Nat.zero_le _,by simpa using hx⟩
  · rintro ⟨w,_,hw⟩
    simpa using hw

theorem sigma_two_iff : SigmaP 2 = NP ↔ NP = coNP := by
  constructor
  · intro eq
    have sub := side
    rw [eq] at sub
    refine Set.Subset.antisymm ?_ sub
    intro L h
    exact mem_complClass.mpr (sub (compl_mem_coNP_iff.mpr h))
  · intro eq
    rw [show 2=1+1 by rfl,SigmaP_succ,pi_one,← eq,projection]

theorem all_positive (eq : NP = coNP) (n : ℕ) : SigmaP (n+1) = NP := by
  induction n with
  | zero => exact sigma_one
  | succ n ih =>
    rw [SigmaP_succ,PiP,ih]
    show polyExistsClass coNP = NP
    rw [← eq,projection]

theorem ph_iff : PH = NP ↔ NP = coNP := by
  constructor
  · intro e
    apply sigma_two_iff.mp
    have lo := SigmaP_subset_SigmaP_succ 1
    have hi := SigmaP_subset_PH 2
    rw [sigma_one] at lo
    rw [e] at hi
    exact Set.Subset.antisymm hi lo
  · intro e
    have lo := SigmaP_subset_PH 1
    rw [sigma_one] at lo
    refine Set.Subset.antisymm ?_ lo
    intro L h
    obtain ⟨n,hn⟩ := mem_PH_iff.mp h
    cases n with
    | zero => exact P_subset_NP hn
    | succ n => rwa [all_positive e n] at hn

end BarrierRoundTrip.CoLevel

#print axioms BarrierRoundTrip.CoLevel.projection
#print axioms BarrierRoundTrip.CoLevel.sigma_two_iff
#print axioms BarrierRoundTrip.CoLevel.ph_iff
