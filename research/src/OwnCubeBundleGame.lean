import OwnCubeBundleMove
import OwnCubeBundleFP
import OwnCubeAliases

/-! The same global refutation program can preserve joint
extendibility for every finite history. A completed history
determines its core uniquely and the program then returns a row
of that very core for every short candidate. -/
namespace CoastlineQ.Own.Cube.Bundle
open Complexity
open KnotRoundTrip.Next Feedback.Native
open FinalWeave.Cube
open scoped Classical
noncomputable section

variable {p c r : W} {S L : List W} {T U : Finset W} {H D R : W → W}

theorem antichain (s : Core p T) (t : Core p U) (sub : T⊆U) : T=U :=
  Finset.Subset.antisymm sub (Classical.byContradiction fun ne => s.whole (t.face _ ⟨sub,ne⟩))

theorem Extend.member (h : Extend p (r::S)) (old : Core p S.toFinset) : r∈S := by
  obtain ⟨U,core,sub⟩ := h
  rw [List.toFinset_cons] at sub
  have same := antichain old core ((Finset.subset_insert ..).trans sub)
  exact List.mem_toFinset.mp (same.symm ▸ sub (Finset.mem_insert_self ..))

theorem Extend.open_iff (h : Extend p S) :
    (∃ c, agrees p c S) ↔ ¬Core p S.toFinset := by
  constructor
  · rintro ⟨c,f,t⟩ core
    exact core.whole ⟨c,f,fun z m => t z (List.mem_toFinset.mp (Finset.mem_toList.mp m))⟩
  intro no
  obtain ⟨T,core,sub⟩ := h
  have lt : S.toFinset ⊂ T := ⟨sub,fun rev => no ((Finset.Subset.antisymm rev sub) ▸ core)⟩
  obtain ⟨c,f,t⟩ := core.face _ lt
  exact ⟨c,f,fun z m => t _ (Finset.mem_toList.mpr (List.mem_toFinset.mpr m))⟩

theorem endpoint (step : Preserves H) (core : Core p S.toFinset) (fee : c.length≤p.length^3) :
    ¬demand p c (output H p S c) ∧ output H p S c∈S := by
  have h := step p S ⟨_,core,le_rfl⟩ c fee
  exact ⟨h.1,h.2.member core⟩

def facing (D H : W → W) (p : W) (S : List W) :=
  output H p S (Feedback.Native.print D p S)

theorem forward (chooseD : chooses D) (step : Preserves H) (compatible : Extend p S)
    (live : ¬Core p S.toFinset) :
    let c := Feedback.Native.print D p S
    let r := facing D H p S
    agrees p c S ∧ ¬demand p c r ∧ r∉S ∧ Extend p (r::S) := by
  have yes := chooseD p S compatible.typed (compatible.open_iff.mpr live)
  obtain ⟨bad,new⟩ := step p S compatible _ yes.1
  exact ⟨yes,bad,fun m => bad (yes.2 _ m),new⟩

def adapt (H : W → W) (S : List W) (z : W) := output H (pairFst z) S (pairSnd z)
theorem ordinary (law : Ordinary H) (S : List W) : Crossing.contest (adapt H S) := by
  intro p valid c
  rw [adapt,pairFst_pair,pairSnd_pair]
  exact law p valid S c

theorem adapt_fp (cheap : H∈FP) (S : List W) : adapt H S∈FP := by
  have u := mem_FP_pair pairFst_mem_FP
    (constFn_mem_FP (pair (List.replicate S.length true) S.flatten))
  exact mem_FP_comp (mem_FP_pair u pairSnd_mem_FP) cheap

theorem response (eq : Complexity.P=Complexity.NP) (cheap : R∈FP) (audit : Crossing.contest R) :
    ∃ H∈FP, Ordinary H ∧ Preserves H ∧
      ∀ S, adapt H S∈FP ∧ Crossing.contest (adapt H S) := by
  obtain ⟨H,fp,law,keeps⟩ := choose eq (possible_fp eq) cheap audit
  exact ⟨H,fp,law,keeps,fun S => ⟨adapt_fp fp S,ordinary law S⟩⟩

def updater (D H : W → W) (u : W) :=
  if pair u (D u)∈Feedback.Native.body then addRow u (H (pair u (D u))) else u

theorem updater_fp (d : D∈FP) (h : H∈FP) : updater D H∈FP := by
  have ok : FPPred (fun z => z∈Feedback.Native.body) := exists_decisionFn_of_mem_P Feedback.Native.cheap
  have input := mem_FP_pair id_mem_FP d
  have b := mem_FP_comp input h
  have first := Cobham.appendFn_mem_FP (constFn_mem_FP [true]) (mem_FP_comp pairSnd_mem_FP pairFst_mem_FP)
  have next := Cobham.appendFn_mem_FP b (mem_FP_comp pairSnd_mem_FP pairSnd_mem_FP)
  exact (ok.comp input).ite_mem_FP (mem_FP_pair pairFst_mem_FP (mem_FP_pair first next)) id_mem_FP

def next (D H : W → W) (p : W) (S : List W) :=
  if agrees p (Feedback.Native.print D p S) S then facing D H p S::S else S

theorem actual (D H : W → W) (ok : widthOK p S) :
    updater D H (pack p S) = pack p (next D H p S) := by
  rw [updater,Feedback.Native.check ok,updated,next,Feedback.Native.print]
  split <;> rfl

theorem legal (choice : chooses D) (ext : Extend p S) :
    agrees p (Feedback.Native.print D p S) S ↔ ¬Core p S.toFinset :=
  ⟨fun h => ext.open_iff.mp ⟨_,h⟩,fun n => choice p S ext.typed (ext.open_iff.mpr n)⟩

end
end CoastlineQ.Own.Cube.Bundle
#print axioms CoastlineQ.Own.Cube.Bundle.endpoint
#print axioms CoastlineQ.Own.Cube.Bundle.response
#print axioms CoastlineQ.Own.Cube.Bundle.updater_fp
