import OwnCubeObservationLive

/-! Computing whether a commitment exists under the same collapse
hypothesis. A counterexample is one feasible extra row missed by
the proposed short code. This is a single fixed word algorithm,
not a separate decoder per history. -/
namespace CoastlineQ.Own.Cube.Observation
open Complexity Complexity.TM
open KnotRoundTrip.Next Feedback.Native
open FinalWeave.Cube
open Port PNP.Replay Bundle Context Plate
open Weave.OddCube (Corner)
open scoped Classical
noncomputable section

namespace Decision
open BarrierRoundTrip
open PNPBlueprint.FixedAlternation.NativeSafety
variable {p r c : W} {S : List W} {D : W → W} {q : Polynomial ℕ}

def conflict (D : W → W) : Language :=
  {w | let u := pairFst (pairFst w)
       let z := pairSnd w
       let code := pairSnd (pairFst w)
       let v := addRow u z
       z.length=Shore.width (page u) ∧ pair v (D v) ∈ Feedback.Native.body ∧
         ¬demand (page u) code z}

theorem cheap (fp : D∈FP) : conflict D ∈ Complexity.P := by
  obtain ⟨_,h⟩ := Shore.contract
  have one : FPPred (fun z => z∈Shore.body) := exists_decisionFn_of_mem_P h.cheap
  have many : FPPred (fun z => z∈Feedback.Native.body) :=
    exists_decisionFn_of_mem_P Feedback.Native.cheap
  have u := mem_FP_comp pairFst_mem_FP pairFst_mem_FP
  have old := mem_FP_comp pairFst_mem_FP pairSnd_mem_FP
  have input := mem_FP_comp u pairFst_mem_FP
  have width := FPPred.eq UnaryFn.index ((uniformCompactRowLength_unary 2).comp input)
  have next := Bundle.addRow_fp u pairSnd_mem_FP
  have test := many.comp (mem_FP_pair next (mem_FP_comp next fp))
  have bad := one.comp (mem_FP_pair (mem_FP_pair input old) pairSnd_mem_FP)
  exact (width.and (test.and bad.not)).mem_P

theorem conflict_iff (choice : chooses D) (typed : widthOK p S) :
    pair (pair (pack p S) c) r∈conflict D ↔
      r∈live p S.toFinset ∧ ¬demand p c r := by
  simp only [conflict,Set.mem_ofPred_eq,pairFst_pair,pairSnd_pair,page_pack,updated,
    live_iff,checks]
  have iff' (a : r.length=Shore.width p) :
      pair (pack p (r::S)) (D (pack p (r::S)))∈Feedback.Native.body ↔
        ∃ d∈cover p S.toFinset, demand p d r := by
    have lt : widthOK p (r::S) := by
      intro z h
      rcases List.mem_cons.mp h with rfl|h
      · exact a
      exact typed _ h
    rw [Feedback.Native.check lt]
    constructor
    · rintro ⟨price,all⟩
      exact ⟨_,from_list.mpr ⟨price,fun _ m => all _ (List.mem_cons_of_mem _ m)⟩,all _ (by simp)⟩
    rintro ⟨d,h,yes⟩
    apply choice _ _ lt
    refine ⟨d,h.1,fun z m => ?_⟩
    rcases List.mem_cons.mp m with rfl|m
    · exact yes
    exact h.2 _ (List.mem_toFinset.mpr m)
  exact ⟨fun ⟨w,a,b⟩ => ⟨⟨w,(iff' w).mp a⟩,b⟩,
    fun ⟨⟨w,a⟩,b⟩ => ⟨w,(iff' w).mpr a,b⟩⟩

def test (D : W → W) (q : Polynomial ℕ) : Language :=
  Feedback.Native.body ∩ (polyExistsLang q (conflict D))ᶜ

theorem inP (eq : Complexity.P=Complexity.NP) (fp : D∈FP) (q : Polynomial ℕ) :
    test D q ∈ Complexity.P := by
  have someRow : polyExistsLang q (conflict D)∈Complexity.P :=
    eq.symm ▸ exists_bound q (cheap fp)
  exact P_inter Feedback.Native.cheap (P_compl someRow)

theorem test_iff (choice : chooses D) (bound : ∀ p, Shore.width p≤q.eval p.length)
    (typed : widthOK p S) :
    pair (pack p S) c ∈ test D q ↔ Least p S.toFinset c := by
  rw [test,Set.mem_inter_iff,Set.mem_compl_iff,Feedback.Native.check typed,
    mem_polyExistsLang,union_live]
  constructor
  · rintro ⟨ok,none⟩
    refine ⟨ok.1,fun r h => ?_⟩
    rcases Finset.mem_union.mp h with old|new
    · exact ok.2 _ (List.mem_toFinset.mp old)
    by_contra fail
    have len := checks.mp (live_iff.mp new).1
    exact none ⟨r,len.trans_le ((bound p).trans (polynomial_eval_mono_nat q
      (by simp only [pack,pair_length];omega))),(conflict_iff choice typed).mpr ⟨new,fail⟩⟩
  intro all
  refine ⟨from_list.mp (restriction Finset.subset_union_left all),?_⟩
  rintro ⟨r,_,bad⟩
  obtain ⟨m,fail⟩ := (conflict_iff choice typed).mp bad
  exact fail (all.2 r (Finset.mem_union_right _ m))

def Finds (H : W → W) := ∀ p S, widthOK p S →
  ((∃ c, Least p S.toFinset c) ↔ Least p S.toFinset (Feedback.Native.print H p S))

theorem decide_and_find (eq : Complexity.P=Complexity.NP) (fp : D∈FP) (choice : chooses D) :
    ∃ H∈FP, ∃ yes : Language, yes∈Complexity.P ∧ Finds H ∧
      ∀ p S, widthOK p S → (pack p S∈yes ↔ ∃ c, Least p S.toFinset c) := by
  obtain ⟨q,h⟩ := Shore.contract
  have check := inP eq fp q
  obtain ⟨H,program,find⟩ := ReturnSearch.selector eq (Polynomial.X^3) check
  let yes := polyExistsLang (Polynomial.X^3) (test D q)
  have relation (p S) (typed : widthOK p S) : pack p S∈yes ↔ ∃ c, Least p S.toFinset c := by
    rw [show yes=polyExistsLang (Polynomial.X^3) (test D q) from rfl,mem_polyExistsLang]
    constructor
    · rintro ⟨c,_,ok⟩
      exact ⟨c,(test_iff choice h.bound typed).mp ok⟩
    rintro ⟨c,best⟩
    refine ⟨c,?_,(test_iff choice h.bound typed).mpr best⟩
    rw [Polynomial.eval_pow,Polynomial.eval_X]
    exact best.1.1.trans (Nat.pow_le_pow_left (by simp only [pack,pair_length];omega :
      p.length≤(pack p S).length) _)
  refine ⟨H,program,yes,eq.symm ▸ exists_bound _ check,?_,relation⟩
  intro p S typed
  exact ⟨fun possible => (test_iff choice h.bound typed).mp
    (find _ ((relation _ _ typed).mpr possible)).2,fun ok => ⟨_,ok⟩⟩

end Decision

end
end CoastlineQ.Own.Cube.Observation
#print axioms CoastlineQ.Own.Cube.Observation.Decision.test_iff
#print axioms CoastlineQ.Own.Cube.Observation.Decision.decide_and_find
