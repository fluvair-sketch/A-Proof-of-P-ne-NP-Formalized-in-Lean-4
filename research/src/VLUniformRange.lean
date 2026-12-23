import VLRange
import ReturnSearch

/-!
Equality of the sets of tables is pointwise. Computing a length-
preserving table match and using a match are uniform problems.
The latter returns an actual witness, not just the cost bit.
-/
namespace VerifierLift.Range
noncomputable section
open scoped Classical
open Complexity Complexity.SAT
open Source (Word)
variable {q : ℕ}

def Uniform := ∃ f ∈ FP, ∀ x, Copy x (f x)

def relation : Language := {z |
    (pairSnd (pairFst z)).length = (pairFst (pairFst z)).length ∧
    (R (pairSnd (pairFst z)) (pairSnd z) ↔
      ThreeSAT.Witness (pairFst (pairFst z)) (pairSnd z))}

theorem relation_pair (x y v : Word) :
    pair (pair x y) v ∈ relation ↔ y.length = x.length ∧ (R y v ↔ ThreeSAT.Witness x v) := by
  simp [relation]

theorem relation_P : relation ∈ P := by
  let f := fun z : Word => pairFst (pairFst z)
  let g := fun z : Word => pairSnd (pairFst z)
  have fx : f ∈ FP := mem_FP_comp pairFst_mem_FP pairFst_mem_FP
  have gy : g ∈ FP := mem_FP_comp pairFst_mem_FP pairSnd_mem_FP
  have lt := FPPred.eq (UnaryFn.length gy) (UnaryFn.length fx)
  have s : FPPred (fun z => z ∈ pairLang ThreeSAT.Witness) :=
    exists_decisionFn_of_mem_P ThreeSAT.pairLang_witness_mem_P
  have t : FPPred (fun z => z ∈ pairLang R) := exists_decisionFn_of_mem_P check
  have h := s.comp (mem_FP_pair fx pairSnd_mem_FP)
  have e := t.comp (mem_FP_pair gy pairSnd_mem_FP)
  apply FPPred.mem_P
  apply (lt.and ((e.and h).or (e.not.and h.not))).of_iff
  intro z
  simp only [relation,Set.mem_ofPred_eq,mem_pairLang_pair,f,g]
  tauto

theorem arbitrary (x : Word) :
    x ∈ polyExistsLang Polynomial.X (polyForallLang (Polynomial.X+1) relation) := by
  obtain ⟨y,h⟩ := covers x
  exact ⟨y,by rw [Polynomial.eval_X,h.1],fun v _ => (relation_pair _ _ _).mpr ⟨h.1,h.2 v⟩⟩

theorem uniform_iff : Uniform ↔ P = NP := by
  constructor
  · rintro ⟨f,hf,all⟩
    have eq : ThreeSAT.language = f ⁻¹' D := Set.ext fun x => outputs (all x)
    exact ThreeSAT.NPHard_language.P_eq_NP_of_mem_P (eq.symm ▸ mem_P_preimage hf fast)
  · intro eq
    obtain ⟨f,hf,ok⟩ := BarrierRoundTrip.ReturnSearch.sigma_selector eq
      Polynomial.X (Polynomial.X+1) relation_P
    refine ⟨f,hf,fun x => ?_⟩
    have test (v : Word) (le : v.length ≤ (pair x (f x)).length+1) :=
      (relation_pair x (f x) v).mp ((ok x (arbitrary x)).2 v (by simpa using le))
    have len := (test [] (Nat.zero_le _)).1
    refine ⟨len,fun v => ?_⟩
    by_cases short : v.length ≤ (pair x (f x)).length + 1
    · exact (test v short).2
    · rw [pair_length] at short
      exact iff_of_false
        (fun h => by have := ThreeSAT.witness_length_le _ _ h.2;omega)
        (fun h => by have := ThreeSAT.witness_length_le _ _ h;omega)

theorem tensor_iff (L : ℕ) {x y : Word} (hx : x.length = L) (hy : y.length = L) :
    atLength L R y = atLength L ThreeSAT.Witness x ↔ Copy x y := by
  refine ⟨fun e => ⟨hy.trans hx.symm,fun v => ?_⟩,fun h => identical h L⟩
  by_cases len : v.length ≤ L+1
  · let w : Tables.Index L := ⟨v,mem_keySet.mpr ⟨len,trivial⟩⟩
    have one := congrArg (fun t : Tensor Carrier (Choice (Tables.Index L)) =>
      t (.inr w) (.inr ((),false)) (.inr ((),true))) e
    by_cases r : R y v <;> by_cases t : ThreeSAT.Witness x v <;>
      simp [atLength,tensor,w,swapM,exchange,r,t] at one ⊢
  · exact iff_of_false
      (fun h => by have := ThreeSAT.witness_length_le _ _ h.2;omega)
      (fun h => by have := ThreeSAT.witness_length_le _ _ h;omega)

theorem original :
    PNP.ArithmeticTransfer.SourceTransfer ↔ ¬ Uniform :=
  BarrierRoundTrip.Positive.Lap.r1_strength.trans (not_congr uniform_iff.symm)

end
end VerifierLift.Range
