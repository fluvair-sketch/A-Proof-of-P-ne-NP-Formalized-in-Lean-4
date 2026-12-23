import CubeMaskSeries
import CubeKUniform

/-! One fixed positive own-page family suffices. Only candidates printed
by the one fixed printer matter. No behaviour outside that promise is
required. The all-input direction uses the library's standard SAT. -/
namespace KnotRoundTrip.Next.Saturation.Mask
open Complexity Complexity.TM Complexity.SAT Complexity.CircuitCode
open CoastlineQ.Own Drop Feedback.Native
open scoped Classical
noncomputable section
variable {j : ℕ} {M : TM j} {q : Polynomial ℕ}

def proper (p c : W) := p∈Shore.Q ∧ c.length≤p.length^3 ∧
  (∀ r, ¬demand p c r → Aliases.init p r)
def yesOn (s : Setting M) (q : Polynomial ℕ) (L : Language) :=
  ∀ φ : CNF, φ.Is3CNF →
  let a := s.input φ.encode
  (a∈L ↔ Drop.output (folded q (pairFst a) (pairSnd a))=1)
def pickOn (s : Setting M) (R : W → W) :=
  ∀ φ : CNF, φ.Is3CNF →
  let a := s.input φ.encode
  ¬Coast.Good Shore.body Shore.width (pairFst a) (pairSnd a) →
    ¬demand (pairFst a) (pairSnd a) (R a)

namespace Setting
variable (s : Setting M)

theorem address (h : Contract q) (φ : CNF) (ok : φ.Is3CNF) :
    let a := s.input φ.encode
    let p := pairFst a
    let c := pairSnd a
    proper p c ∧
      (φ.Satisfiable ↔ ¬Coast.Good Shore.body Shore.width p c) ∧
      (φ.Satisfiable ↔ Drop.output (folded q p c)=0xd93) ∧
      (¬φ.Satisfiable ↔ Drop.output (folded q p c)=1) := by
  simp only [input,pairFst_pair,pairSnd_pair]
  obtain ⟨yes,l,tag,_,truth⟩ := s.shape ok
  have dom := ((Shore.original _).mp yes).1
  refine ⟨⟨yes,l,tag⟩,truth,?_,?_⟩
  · have a : ¬Crossing.Full (s.page φ.encode.length) (s.plan φ.encode).encode ↔
        ¬Coast.Good Shore.body Shore.width (s.page φ.encode.length) (s.plan φ.encode).encode :=
      not_congr (and_iff_right dom)
    rw [truth,←a,cellwise h]
    by_cases bad : ¬Crossing.Full (s.page φ.encode.length) (s.plan φ.encode).encode
    · rw [decide_eq_true bad]
      exact iff_of_true bad words.2
    rw [decide_eq_false bad]
    exact iff_of_false bad (fun v => (by decide : (1 : BitVec 12) ≠ 0xd93) (words.1.symm.trans v))
  rw [truth,not_not,ordinary h]
  exact (and_iff_right dom).symm

theorem all_sat (h : Contract q) (x : W) :
    let a := s.input (ThreeSAT.reduction x)
    proper (pairFst a) (pairSnd a) ∧
    (x∈SAT.language ↔ Drop.output (folded q (pairFst a) (pairSnd a))=0xd93) ∧
    (x∉SAT.language ↔ Drop.output (folded q (pairFst a) (pairSnd a))=1) := by
  obtain ⟨φ,e,l⟩ := BarrierRoundTrip.Lift.canonical x
  have truth : x∈SAT.language ↔ φ.Satisfiable := by
    rw [ThreeSAT.mem_language_iff_reduction_mem,e,ThreeSAT.encode_mem_language_iff,and_iff_right l]
  rw [e]
  have v := s.address h φ l
  exact ⟨v.1,truth.trans v.2.2.1,(not_congr truth).trans v.2.2.2⟩

theorem only_prints (h : Contract q) :
    (∃ L∈Complexity.P, yesOn s q L) ↔ Complexity.P=Complexity.NP := by
  constructor
  · rintro ⟨L,lp,law⟩
    have reduction : SAT.language ≤ₚ Lᶜ := by
      refine ⟨_,mem_FP_comp ThreeSAT.reduction_mem_FP s.uniform,fun x => ?_⟩
      obtain ⟨φ,e,k⟩ := BarrierRoundTrip.Lift.canonical x
      have a := (s.all_sat h x).2.2
      rw [e] at a
      simp only [Function.comp_apply,e,Set.mem_compl_iff]
      exact not_not.symm.trans (not_congr (a.trans (law φ k).symm))
    exact SAT.NPHard_language.P_eq_NP_of_mem_P (reduction.mem_P (P_compl lp))
  intro e
  have g := Drop.Compiled.read (Drop.Compiled.compile e) q Drop.rules (Drop.real_level h).1
  refine ⟨_,g,fun φ _ => ?_⟩
  simp only [input,pairFst_pair,pairSnd_pair,Set.mem_ofPred_eq]
  rfl

theorem only_replies : (∃ R∈FP, pickOn s R) ↔ Complexity.P=Complexity.NP := by
  constructor
  · rintro ⟨R,fp,t⟩
    obtain ⟨q,h⟩ := Shore.contract
    apply (s.only_prints h).mp
    have f := mem_FP_pair id_mem_FP fp
    refine ⟨_,mem_P_preimage f h.cheap,fun φ ok => ?_⟩
    have use := t φ ok
    have v := (s.address h φ ok).1.1
    simp only [input,pairFst_pair,pairSnd_pair] at use v ⊢
    let p := s.page φ.encode.length
    let c := (s.plan φ.encode).encode
    have d : p∈Shore.dom := ((Shore.original _).mp v).1
    change demand p c (R (pair p c)) ↔ Drop.output (folded q p c)=1
    rw [ordinary h]
    refine ⟨fun on => ⟨d,Classical.byContradiction fun no => use no on⟩,fun u => ?_⟩
    by_cases w : (R (pair p c)).length=Shore.width p
    · exact u.2 _ w
    exact h.off _ _ _ d w
  intro e
  obtain ⟨R,fp,u⟩ := (Shore.solutions e).2
  refine ⟨R,fp,fun φ ok => ?_⟩
  simp only [input,pairFst_pair,pairSnd_pair]
  have d := ((Shore.original _).mp (s.shape ok).1).1
  exact fun no => ((u _ d _).mp no).2

end Setting
end
end KnotRoundTrip.Next.Saturation.Mask
