import OwnCubeBundleData

/-! Conditional complexity of the existing bundle certificate.
The parser always uses the declared count and the prescribed
fixed-width slices. No promise about input formatting is needed. -/
namespace CoastlineQ.Own.Cube.Bundle
open Complexity
open BarrierRoundTrip
open PNPBlueprint.FixedAlternation.NativeSafety
open KnotRoundTrip.Next Feedback.Native
open scoped Classical
noncomputable section

variable {U B C R : W → W} {I : W → ℕ}

private theorem page_fp (u : U∈FP) : (fun z => page (U z))∈FP :=
  mem_FP_comp u pairFst_mem_FP

private theorem count_fp (u : U∈FP) : UnaryFn (fun z => count (U z)) :=
  UnaryFn.length (mem_FP_comp (mem_FP_comp u pairSnd_mem_FP) pairFst_mem_FP)

private theorem line_fp (u : U∈FP) (i : UnaryFn I) :
    (fun z => line (U z) (I z))∈FP := by
  have w := (uniformCompactRowLength_unary 2).comp (page_fp u)
  have d := mem_FP_comp (mem_FP_comp u pairSnd_mem_FP) pairSnd_mem_FP
  exact take_mem_FP (drop_mem_FP d (i.mul w)) w

private theorem copy_fp (u : U∈FP) (b : B∈FP) (i : UnaryFn I) :
    (fun z => copy (U z) (B z) (I z))∈FP := by
  have len := (UnaryFn.length (page_fp u)).pow_const 3
  have w := ((UnaryFn.const 2).mul len).add (UnaryFn.const 2)
  exact mem_FP_comp (take_mem_FP (drop_mem_FP b (i.mul w)) w) pairFst_mem_FP

private theorem demand_fp (u : U∈FP) (c : C∈FP) (r : R∈FP) :
    FPPred (fun z => demand (page (U z)) (C z) (R z)) := by
  obtain ⟨_,contract⟩ := Shore.contract
  have test : FPPred (fun z => z∈Shore.body) := exists_decisionFn_of_mem_P contract.cheap
  exact test.comp (mem_FP_pair (mem_FP_pair (page_fp u) c) r)

theorem allowed_fp (u : U∈FP) (b : B∈FP) (r : R∈FP) :
    FPPred (fun z => allowed (U z) (B z) (R z)) := by
  have len := FPPred.eq (UnaryFn.length r) ((uniformCompactRowLength_unary 2).comp (page_fp u))
  have uu := mem_FP_comp pairFst_mem_FP u
  have bb := mem_FP_comp pairFst_mem_FP b
  have rr := mem_FP_comp pairFst_mem_FP r
  have line := line_fp uu UnaryFn.index
  have same := nativeStepWordEq_FP rr line
  have test := demand_fp uu (copy_fp uu bb UnaryFn.index) rr
  refine (len.and (FPPred.forall_lt (count_fp u) (same.or test))).of_iff fun z => ?_
  simp only [allowed,Function.comp_apply,pairFst_pair,pairSnd_pair,List.length_replicate]
  rfl

private theorem private_fp (u : U∈FP) (b : B∈FP) :
    FPPred (fun z => privateRows (U z) (B z)) := by
  have uu := mem_FP_comp pairFst_mem_FP u
  have bb := mem_FP_comp pairFst_mem_FP b
  have cc := copy_fp uu bb UnaryFn.index
  have rr := line_fp uu UnaryFn.index
  have fee := FPPred.le (UnaryFn.length cc) ((UnaryFn.length (page_fp uu)).pow_const 3)
  have miss := (demand_fp uu cc rr).not
  have good := allowed_fp uu bb rr
  refine (FPPred.forall_lt (count_fp u) (fee.and (miss.and good))).of_iff fun z => ?_
  simp only [privateRows,Function.comp_apply,pairFst_pair,pairSnd_pair,List.length_replicate]

/-- Inner witnesses are ordinary rows of the actual page width. -/
private def violation : Language :=
  {z | let u := pairFst (pairFst (pairFst z))
       let b := pairSnd (pairFst (pairFst z))
       let c := pairSnd (pairFst z)
       let r := pairSnd z
       allowed u b r ∧ ¬demand (page u) c r}

private theorem violation_P : violation∈Complexity.P := by
  have pair0 := mem_FP_comp pairFst_mem_FP pairFst_mem_FP
  have u := mem_FP_comp pair0 pairFst_mem_FP
  have b := mem_FP_comp pair0 pairSnd_mem_FP
  have c := mem_FP_comp pairFst_mem_FP pairSnd_mem_FP
  exact ((allowed_fp u b pairSnd_mem_FP).and (demand_fp u c pairSnd_mem_FP).not).mem_P

/-- The outer existential cap is merely an encoding bound. This
predicate separately rechecks the actual page's cubic budget. -/
private def escape (q : Polynomial ℕ) : Language :=
  {z | (pairSnd z).length≤(page (pairFst (pairFst z))).length^3 ∧
        z∉polyExistsLang q violation}

private theorem escape_P (collapse : Complexity.P=Complexity.NP) (q : Polynomial ℕ) :
    escape q∈Complexity.P := by
  have one : polyExistsLang q violation∈Complexity.P := collapse.symm ▸ exists_bound q violation_P
  have test : FPPred (fun z => z∈polyExistsLang q violation) := exists_decisionFn_of_mem_P one
  have u := mem_FP_comp pairFst_mem_FP pairFst_mem_FP
  have fee := FPPred.le UnaryFn.index ((UnaryFn.length (page_fp u)).pow_const 3)
  exact (fee.and test.not).mem_P

private theorem violation_iff {q : Polynomial ℕ} (width : ∀ p, Shore.width p≤q.eval p.length)
    (u b c : W) :
    pair (pair u b) c∈polyExistsLang q violation ↔
      ∃ r : W, allowed u b r ∧ ¬demand (page u) c r := by
  simp only [mem_polyExistsLang,violation,Set.mem_ofPred_eq,pairFst_pair,pairSnd_pair]
  constructor
  · rintro ⟨r,_,h⟩
    exact ⟨r,h⟩
  rintro ⟨r,a,m⟩
  have short : (page u).length≤u.length := pairFst_length_le u
  exact ⟨r,a.1.trans_le ((width _).trans (polynomial_eval_mono_nat q
    (by simp only [pair_length];omega))),a,m⟩

private theorem blocked_iff {q : Polynomial ℕ} (width : ∀ p, Shore.width p≤q.eval p.length)
    (u b : W) :
    pair u b∉polyExistsLang (Polynomial.X^3) (escape q) ↔ blocked u b := by
  have escaped (c : W) : pair (pair u b) c∈escape q ↔
      c.length≤(page u).length^3 ∧ ¬∃ r : W, allowed u b r ∧ ¬demand (page u) c r := by
    simp only [escape,Set.mem_ofPred_eq,pairFst_pair,pairSnd_pair,violation_iff width]
  simp only [mem_polyExistsLang,Polynomial.eval_pow,Polynomial.eval_X,escaped]
  constructor
  · intro no c short
    by_contra pass
    have address : (page u).length≤(pair u b).length :=
      (pairFst_length_le u).trans (by rw [pair_length];omega)
    exact no ⟨c,short.trans (Nat.pow_le_pow_left address 3),short,pass⟩
  rintro all ⟨c,_,short,miss⟩
  exact miss (all _ short)

private def verify : Language := {z | certificate (pairFst z) (pairSnd z)}

private theorem verify_P (collapse : Complexity.P=Complexity.NP) : verify∈Complexity.P := by
  obtain ⟨q,contract⟩ := Shore.contract
  have bad : polyExistsLang (Polynomial.X^3) (escape q)∈Complexity.P :=
    collapse.symm ▸ exists_bound _ (escape_P collapse q)
  have check : FPPred (fun z => z∈polyExistsLang (Polynomial.X^3) (escape q)) :=
    exists_decisionFn_of_mem_P bad
  have enclosed := (check.not.comp (mem_FP_pair pairFst_mem_FP pairSnd_mem_FP)).of_iff
    (fun z => blocked_iff contract.bound (pairFst z) (pairSnd z))
  exact ((private_fp pairFst_mem_FP pairSnd_mem_FP).and enclosed).mem_P

private theorem verify_iff (u b : W) : pair u b∈verify ↔ certificate u b := by
  simp only [verify,Set.mem_ofPred_eq,pairFst_pair,pairSnd_pair]

private theorem possible_iff (u : W) : u∈polyExistsLang budget verify ↔ Possible u := by
  simp only [Possible,mem_polyExistsLang,verify_iff]

theorem certificate_fp (collapse : Complexity.P=Complexity.NP)
    (u : U∈FP) (b : B∈FP) : FPPred (fun z => certificate (U z) (B z)) := by
  have test : FPPred (fun z => z∈verify) := exists_decisionFn_of_mem_P (verify_P collapse)
  exact (test.comp (mem_FP_pair u b)).of_iff (fun z => verify_iff (U z) (B z))

theorem possible_fp (collapse : Complexity.P=Complexity.NP) : FPPred (fun u => Possible u) := by
  have language : polyExistsLang budget verify∈Complexity.P :=
    collapse.symm ▸ exists_bound budget (verify_P collapse)
  have check : FPPred (fun u => u∈polyExistsLang budget verify) :=
    exists_decisionFn_of_mem_P language
  exact check.of_iff possible_iff

theorem certify (collapse : Complexity.P=Complexity.NP) :
    ∃ G∈FP, ∀ u, Possible u → (G u).length≤budget.eval u.length ∧ certificate u (G u) := by
  obtain ⟨G,fp,correct⟩ := ReturnSearch.selector collapse budget (verify_P collapse)
  refine ⟨G,fp,fun u yes => ?_⟩
  obtain ⟨fee,proof⟩ := correct u ((possible_iff u).mpr yes)
  exact ⟨fee,(verify_iff _ _).mp proof⟩

end
end CoastlineQ.Own.Cube.Bundle
#print axioms CoastlineQ.Own.Cube.Bundle.certificate_fp
#print axioms CoastlineQ.Own.Cube.Bundle.possible_fp
#print axioms CoastlineQ.Own.Cube.Bundle.certify
