import OwnCubeBundleApply

/-! For a feasible list, choose a new short code which can itself
be kept. First try the unmodified global preferred chooser. It
never needs to be replaced while a one-fault reply is possible. -/
namespace CoastlineQ.Own.Cube.Bundle
open Complexity
open BarrierRoundTrip
open KnotRoundTrip.Next Feedback.Native
open FinalWeave.Cube
open scoped Classical
noncomputable section

variable {p b c r : W} {S : List W} {D H F : W → W}

def good (H : W → W) (p : W) (S : List W) (b c : W) :=
  agrees p c S ∧ Continue p S b c (report H p S b c)

theorem cert_iff (typed : widthOK p S) (prior : certificate (pack p S) b)
    (refute : Keeps H) : (∃ c, good H p S b c) ↔ ∃ c, agrees p c S := by
  constructor
  · exact fun ⟨c,h⟩ => ⟨c,h.1⟩
  intro openNow
  obtain ⟨T,core,all⟩ := (frozen typed).mp prior
  have active := (Extend.open_iff (p:=p) (S:=S) ⟨T,core,all.sub⟩).mp openNow
  have outside : ¬T⊆S.toFinset := fun rev => active ((Finset.Subset.antisymm rev all.sub) ▸ core)
  obtain ⟨z,u,fresh⟩ := Finset.not_subset.mp outside
  obtain ⟨c,price,only⟩ := missing core u
  have plus : Continue p S b c z := (tied typed).mpr ⟨T,core,⟨u,price,only⟩,all⟩
  have effect := refute p S b c ⟨z,(only _ u).mpr rfl,plus⟩
  exact ⟨c,(tension typed plus (fun m => fresh (List.mem_toFinset.mpr m))).1,effect.2⟩

theorem solo_first (typed : widthOK p S) (prior : certificate (pack p S) b)
    (refute : Keeps H) (pass : agrees p c S) (unique : Solo p c) :
    good H p S b c := by
  obtain ⟨T,core,all⟩ := (frozen typed).mp prior
  obtain ⟨z,size,one⟩ := unique
  have hit := (compulsory (show Fault p c z from ⟨pass.1,size,one⟩)).2 T core
  have next : Continue p S b c z :=
    (tied typed).mpr ⟨T,core,⟨hit,pass.1,fun r m => one r (core.typed r m)⟩,all⟩
  exact ⟨pass,(refute _ _ _ _ ⟨z,(one _ size).mpr rfl,next⟩).2⟩

def offers (H : W → W) : Language :=
  {z | let s := pairFst z
       let u := pairFst s
       let b := pairSnd s
       let c := pairSnd z
       pair u c∈Feedback.Native.body ∧ extendAt u b c (H (pair s c))}

theorem offers_iff (typed : widthOK p S) :
    pair (session p S b) c∈offers H ↔ good H p S b c := by
  simp only [offers,Set.mem_ofPred_eq,pairFst_pair,pairSnd_pair,session,
    Feedback.Native.check typed,packet_iff,good,report]

theorem offers_P (eq : Complexity.P=Complexity.NP) (fast : H∈FP) : offers H∈Complexity.P := by
  have read : FPPred (fun z => z∈Feedback.Native.body) :=
    exists_decisionFn_of_mem_P Feedback.Native.cheap
  have u := mem_FP_comp pairFst_mem_FP pairFst_mem_FP
  have b := mem_FP_comp pairFst_mem_FP pairSnd_mem_FP
  have v := read.comp (mem_FP_pair u pairSnd_mem_FP)
  have r := mem_FP_comp (mem_FP_pair pairFst_mem_FP pairSnd_mem_FP) fast
  exact (v.and (extendAt_fp eq u b pairSnd_mem_FP r)).mem_P

def Prints (H F : W → W) :=
  ∀ p S b, widthOK p S → certificate (pack p S) b →
    (∃ c, agrees p c S) → good H p S b (F (session p S b))

def Tries (D H F : W → W) :=
  ∀ p S b, widthOK p S → good H p S b (Feedback.Native.print D p S) →
    F (session p S b)=Feedback.Native.print D p S

def Chooses (F : W → W) :=
  ∀ p S b, widthOK p S → (∃ c, agrees p c S) → agrees p (F (session p S b)) S

set_option maxHeartbeats 650000 in
theorem printer (eq : Complexity.P=Complexity.NP) (fast : H∈FP) (refute : Keeps H)
    (price : D∈FP) (pick : chooses D) :
    ∃ F∈FP, Chooses F ∧ Prints H F ∧ Tries D H F := by
  have ok := offers_P eq fast
  have test : FPPred (fun z => z∈offers H) := exists_decisionFn_of_mem_P ok
  obtain ⟨G,fp,solves⟩ := ReturnSearch.selector eq (Polynomial.X^3) ok
  let old := fun z => D (pairFst z)
  let accept := fun z c => pair z c∈offers H
  let F := fun z => if accept z (old z) then old z
    else if accept z (G z) then G z else old z
  have prior : old∈FP := mem_FP_comp pairFst_mem_FP price
  have f : F∈FP := (test.comp (mem_FP_pair id_mem_FP prior)).ite_mem_FP prior
    ((test.comp (mem_FP_pair id_mem_FP fp)).ite_mem_FP fp prior)
  have prefer (z) (h : accept z (old z)) : F z = old z := ite_eq_left h
  have law (z) : F z = old z ∨ accept z (F z) := by
    unfold F
    split
    · exact .inl rfl
    split
    · next hit => exact .inr hit
    exact .inl rfl
  have exactOld (p S b) : old (session p S b)=Feedback.Native.print D p S := by
    rw [session];simp only [old,pairFst_pair];rfl
  refine ⟨F,f,?_,?_,?_⟩
  · intro p S b typed possible
    rcases law (session p S b) with same|correct
    · rw [same,exactOld];exact pick p S typed possible
    exact ((offers_iff typed).mp correct).1
  · intro p S b typed cert possible
    obtain ⟨c,w⟩ := (cert_iff typed cert refute).mpr possible
    let z := session p S b
    have low : p.length≤z.length := by simp only [z,session,pack,pair_length];omega
    have feasible : z∈polyExistsLang (Polynomial.X^3) (offers H) := by
      apply mem_polyExistsLang.mpr
      refine ⟨c,?_,(offers_iff typed).mpr w⟩
      rw [Polynomial.eval_pow,Polynomial.eval_X]
      exact w.1.1.trans (Nat.pow_le_pow_left low _)
    have pass : accept z (G z) := (solves z feasible).2
    apply (offers_iff typed).mp
    change accept z (F z)
    by_cases use : accept z (old z)
    · rw [prefer z use];exact use
    rw [show F z=G z by unfold F;rw [ite_eq_right use,ite_eq_left pass]]
    exact pass
  intro p S b typed goodOld
  rw [←exactOld p S b] at goodOld ⊢
  exact prefer _ ((offers_iff typed).mpr goodOld)

end
end CoastlineQ.Own.Cube.Bundle
#print axioms CoastlineQ.Own.Cube.Bundle.cert_iff
#print axioms CoastlineQ.Own.Cube.Bundle.solo_first
#print axioms CoastlineQ.Own.Cube.Bundle.printer
