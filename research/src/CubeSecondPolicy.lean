import CubeSecondSeries

/-! Global correctness admits two different policies. One prioritizes
the public initial head test. The other deliberately reports a different
semantic class whenever at least two classes fail. Both reproduce the
same projected block on all data. -/
namespace KnotRoundTrip.Next.Saturation.Mask.Puncture
open Complexity BarrierRoundTrip Feedback.Native Drop
open scoped Classical
noncomputable section
variable {q : Polynomial ℕ} {p c : W} {R F : W → W}

def homeFirst (R : W → W) (v : W) :=
  if demand (pairFst v) (pairSnd v) (Head.automatic (pairFst v)) then R v
  else Head.automatic (pairFst v)

def different (F : W → W) (v : W) :=
  if demand (pairFst v) (pairSnd (F v)) (Head.automatic (pairFst v))
  then pairFst (pairFst (F v))
  else pairSnd (pairFst (F v))

def outsideFirst (F R : W → W) (v : W) :=
  if v∈splitLanguage then different F v else homeFirst R v

theorem priority_fp (h : R∈FP) : homeFirst R∈FP := by
  have a := mem_FP_comp pairFst_mem_FP Head.automatic_fp
  exact (evaluate_fp pairFst_mem_FP pairSnd_mem_FP a).ite_mem_FP h a

theorem alt_fp (h : F∈FP) : different F∈FP := by
  have a := mem_FP_comp pairFst_mem_FP Head.automatic_fp
  have b := mem_FP_comp h pairFst_mem_FP
  have c := mem_FP_comp h pairSnd_mem_FP
  have l := mem_FP_comp b pairFst_mem_FP
  have r := mem_FP_comp b pairSnd_mem_FP
  exact (evaluate_fp pairFst_mem_FP c a).ite_mem_FP l r

theorem priority (a : Crossing.contest R) : Crossing.contest (homeFirst R) := by
  obtain ⟨_,h⟩ := Shore.contract
  intro p dom c
  refine ⟨fun miss => ?_,fun k all => k.2 (all _ k.1)⟩
  simp only [homeFirst,pairFst_pair,pairSnd_pair]
  split
  · exact (a p dom c).mp miss
  rename_i bad
  exact ⟨Classical.byContradiction fun e => bad (h.off _ _ _ dom e),bad⟩

theorem other (pick : ∀ v∈splitLanguage, pair v (F v)∈reason)
    (existsTwo : pair p c∈splitLanguage) :
    let y := different F (pair p c)
    Coast.Miss Shore.body Shore.width p c y ∧
      ¬ Semantic.same p (Head.automatic p) y := by
  have k := pick _ existsTwo
  simp only [reason,Set.mem_ofPred_eq,pairFst_pair,pairSnd_pair,witness] at k
  obtain ⟨_,l,r,small,first,second,d,n⟩ := k
  simp only [different,pairFst_pair]
  split
  · rename_i yes
    exact ⟨⟨l,first⟩,fun e => d ((e _ small).mp yes)⟩
  rename_i no
  exact ⟨⟨r,second⟩,fun e => no ((e _ small).mpr n)⟩

theorem alternative (a : Crossing.contest R)
    (pick : ∀ v∈splitLanguage, pair v (F v)∈reason) :
    Crossing.contest (outsideFirst F R) := by
  intro p dom c
  refine ⟨fun miss => ?_,fun k all => k.2 (all _ k.1)⟩
  rw [outsideFirst]
  split
  · rename_i yes; exact (other pick yes).1
  exact ((priority a) p dom c).mp miss

theorem policies (e : Complexity.P=Complexity.NP) :
    ∃ A B : W → W, A∈FP ∧ B∈FP ∧ Crossing.contest A ∧ Crossing.contest B ∧
      ∀ p c, ¬demand p c (Head.automatic p) →
        A (pair p c)=Head.automatic p ∧
        (A (pair p c)=B (pair p c) ↔ pair p c∉splitLanguage) ∧
        (Semantic.same p (A (pair p c)) (B (pair p c)) ↔ pair p c∉splitLanguage) ∧
        ∀ q, Contract q → physical p c (A (pair p c))=folded q p c ∧
          physical p c (B (pair p c))=folded q p c := by
  obtain ⟨q,h⟩ := Shore.contract
  obtain ⟨R,fp,law⟩ := Coast.audit h e
  obtain ⟨F,fast,yes⟩ := ReturnSearch.selector e (ceiling q) reason_poly
  have ok (v) (t : v∈splitLanguage) : pair v (F v)∈reason :=
    (yes v ((expanded h) ▸ t)).2
  have y : splitLanguage∈Complexity.P := e.symm ▸ poly
  have judge : FPPred (fun z => z∈splitLanguage) := exists_decisionFn_of_mem_P y
  have build : outsideFirst F R∈FP := judge.ite_mem_FP (alt_fp fast) (priority_fp fp)
  have home := priority law
  have alt := alternative law ok
  refine ⟨_,_,priority_fp fp,build,home,alt,fun p c bad => ?_⟩
  have prior : homeFirst R (pair p c)=Head.automatic p := by
    simp only [homeFirst,pairFst_pair,pairSnd_pair,ite_eq_right bad]
  have same : Semantic.same p (homeFirst R (pair p c)) (outsideFirst F R (pair p c)) ↔
      pair p c∉splitLanguage := by
    rw [outsideFirst]
    split
    · rename_i k
      rw [prior]
      exact iff_of_false (other ok k).2 (not_not.mpr k)
    rename_i no
    exact iff_of_true (Semantic.refl _ _) no
  have coincide : homeFirst R (pair p c) = outsideFirst F R (pair p c) ↔ pair p c∉splitLanguage :=
    ⟨fun eq => same.mp (by rw [eq];exact Semantic.refl _ _),
      fun miss => by rw [outsideFirst,ite_eq_right miss]⟩
  exact ⟨prior,coincide,same,fun _ kc => ⟨(project_row kc home _ _).symm,(project_row kc alt _ _).symm⟩⟩

end
end KnotRoundTrip.Next.Saturation.Mask.Puncture

