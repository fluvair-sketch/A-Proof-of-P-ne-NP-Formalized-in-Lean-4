import StaticReturn

/-! Which targets can be sent to the genuine fixed 3-SAT board by a
uniform public transformation? The characterization includes the upper
direction for arbitrary many-one preimages. -/
namespace BarrierRoundTrip.Static
open Complexity Polynomial
open scoped Classical
noncomputable section

def clip (p : Polynomial ℕ) (f : W → W) (z : W) :=
  let u := f (pairFst z)
  pair u ((pairSnd z).take (p.eval u.length))

theorem clip_fp (p : Polynomial ℕ) {f : W → W} (fp : f ∈ FP) : clip p f ∈ FP := by
  have first := mem_FP_comp pairFst_mem_FP fp
  have len := (UnaryFn.length (polyRulerFn_mem_FP p first)).of_eq
    (g:=fun z => p.eval (f (pairFst z)).length) (fun _ => polyRuler_length _ _)
  exact mem_FP_pair first (take_mem_FP pairSnd_mem_FP len)

theorem backward {L H : Language} (red : L ≤ₚ H) (h : H ∈ SigmaP 2) : L ∈ SigmaP 2 := by
  obtain ⟨f,fp,e⟩ := red
  rw [show 2=1+1 by rfl,SigmaP_succ,CoLevel.pi_one] at h ⊢
  obtain ⟨p,S,low,rfl⟩ := h
  obtain ⟨q,bound⟩ := Cobham.output_length_poly_of_mem_FP fp
  have mem : clip p f ⁻¹' S ∈ coNP :=
    mem_complClass.mpr (mem_NP_preimage (clip_fp p fp) (mem_complClass.mp low))
  refine ⟨p.comp q,_,mem,?_⟩
  ext x
  rw [e]
  simp only [mem_polyExistsLang,Set.mem_preimage,clip,pairFst_pair,pairSnd_pair,eval_comp]
  constructor
  · rintro ⟨w,small,ok⟩
    exact ⟨w,small.trans (polynomial_eval_mono_nat p (bound x)),
      by rw [List.take_of_length_le small];exact ok⟩
  · rintro ⟨w,_,ok⟩
    exact ⟨_,List.length_take_le _ _,ok⟩

theorem reaches {H : Language} (h : Complete H) (T : Language) :
    T ≤ₚ H ↔ T ∈ SigmaP 2 :=
  ⟨fun red => backward red h.1,h.2 T⟩

theorem trichotomy (T : Language) :
    (T ≤ₚ scalar ↔ T ∈ SigmaP 2) ∧
    (T ≤ₚ named ↔ T ∈ SigmaP 2) ∧
    (T ≤ₚ released ↔ T ∈ NP) := by
  refine ⟨reaches both_complete.1 T,reaches both_complete.2 T,?_,Release.complete.2 T⟩
  rintro ⟨f,fp,e⟩
  rw [show T = f ⁻¹' released from Set.ext e]
  exact mem_NP_preimage fp Release.complete.1

theorem decision_vs_selection :
    (scalar ∈ P ↔ RoundTrip) ∧ (named ∈ P ↔ RoundTrip) ∧ (released ∈ P ↔ RoundTrip) := by
  rw [roundtrip_iff]
  exact ⟨decision_iff both_complete.1,decision_iff both_complete.2,
    Release.complete.mem_P_iff_P_eq_NP⟩

end
end BarrierRoundTrip.Static

#print axioms BarrierRoundTrip.Static.backward
#print axioms BarrierRoundTrip.Static.trichotomy
#print axioms BarrierRoundTrip.Static.decision_vs_selection
