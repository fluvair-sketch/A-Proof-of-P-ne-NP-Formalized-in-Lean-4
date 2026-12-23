import OwnCubeBundleKeep
import OwnCubeBundleRun

/-! Select the next original test from the page, the recorded
history and the current candidate. The new row may not replace
any previous witness. A global fallback preserves the ordinary
refutation law on arbitrary and incompatible histories. -/
namespace CoastlineQ.Own.Cube.Bundle
open Complexity
open PNPBlueprint.FixedAlternation.NativeSafety
open BarrierRoundTrip
open KnotRoundTrip.Next Feedback.Native
open FinalWeave.Cube
open scoped Classical
noncomputable section

variable {p b c r : W} {S : List W} {H R : W → W}

def session (p : W) (S : List W) (b : W) := pair (pack p S) b
def report (H : W → W) (p : W) (S : List W) (b c : W) := H (pair (session p S b) c)
def Honest (H : W → W) :=
  ∀ p∈Shore.dom, ∀ S b c, ¬Coast.Good Shore.body Shore.width p c ↔
    Coast.Miss Shore.body Shore.width p c (report H p S b c)
def Keeps (H : W → W) :=
  ∀ p S b c, (∃ r, ¬demand p c r ∧ Continue p S b c r) →
    let r := report H p S b c
    ¬demand p c r ∧ Continue p S b c r

def extendAt (u b c r : W) :=
  r.length=Shore.width (page u) ∧ c.length≤(page u).length^3 ∧
    certificate (addRow u r) (pad (page u) c++b)

theorem packet_iff (p : W) (S : List W) (b c r : W) :
    extendAt (pack p S) b c r ↔ Continue p S b c r := by
  rw [extendAt,updated,page_pack];rfl

variable {Y B C V : W → W}

theorem pad_fp (a : Y∈FP) (h : C∈FP) : (fun z => pad (Y z) (C z))∈FP := by
  have n := ((UnaryFn.length a).pow_const 3).sub (UnaryFn.length h)
  exact mem_FP_pair h (((UnaryFn.const 2).mul n).replicate_mem_FP false)

theorem addRow_fp (a : Y∈FP) (b : V∈FP) : (fun z => addRow (Y z) (V z))∈FP := by
  have s := mem_FP_comp a pairSnd_mem_FP
  have k := Cobham.appendFn_mem_FP (constFn_mem_FP [true]) (mem_FP_comp s pairFst_mem_FP)
  have w := Cobham.appendFn_mem_FP b (mem_FP_comp s pairSnd_mem_FP)
  exact mem_FP_pair (mem_FP_comp a pairFst_mem_FP) (mem_FP_pair k w)

theorem extendAt_fp (eq : Complexity.P=Complexity.NP)
    (u : Y∈FP) (b : B∈FP) (c : C∈FP) (r : V∈FP) :
    FPPred (fun z => extendAt (Y z) (B z) (C z) (V z)) := by
  have p := mem_FP_comp u pairFst_mem_FP
  have w := FPPred.eq (UnaryFn.length r) ((uniformCompactRowLength_unary 2).comp p)
  have fee := FPPred.le (UnaryFn.length c) ((UnaryFn.length p).pow_const 3)
  have ok := certificate_fp eq (addRow_fp u r) (Cobham.appendFn_mem_FP (pad_fp p c) b)
  exact w.and (fee.and ok)

private def proposals : Language :=
  {z | let u := pairFst (pairFst (pairFst z))
       let b := pairSnd (pairFst (pairFst z))
       let c := pairSnd (pairFst z)
       let r := pairSnd z
       ¬demand (page u) c r ∧ extendAt u b c r}

private theorem fast (eq : Complexity.P=Complexity.NP) : proposals∈Complexity.P := by
  obtain ⟨_,h⟩ := Shore.contract
  have body : FPPred (fun z => z∈Shore.body) := exists_decisionFn_of_mem_P h.cheap
  have s := mem_FP_comp pairFst_mem_FP pairFst_mem_FP
  have u := mem_FP_comp s pairFst_mem_FP
  have b := mem_FP_comp s pairSnd_mem_FP
  have p := mem_FP_comp u pairFst_mem_FP
  have c := mem_FP_comp pairFst_mem_FP pairSnd_mem_FP
  have a := body.comp (mem_FP_pair (mem_FP_pair p c) pairSnd_mem_FP)
  exact (a.not.and (extendAt_fp eq u b c pairSnd_mem_FP)).mem_P

private theorem proposal_iff :
    pair (pair (session p S b) c) r∈proposals ↔ ¬demand p c r ∧ Continue p S b c r := by
  simp only [proposals,session,Set.mem_ofPred_eq,pairFst_pair,pairSnd_pair,page_pack,packet_iff]

theorem recommend (eq : Complexity.P=Complexity.NP) (fp : R∈FP) (audit : Crossing.contest R) :
    ∃ H∈FP, Honest H ∧ Keeps H := by
  obtain ⟨q,contract⟩ := Shore.contract
  have test : FPPred (fun z => z∈proposals) := exists_decisionFn_of_mem_P (fast eq)
  obtain ⟨h,u,pick⟩ := ReturnSearch.selector eq q (fast eq)
  let fallback := fun z => R (pair (page (pairFst (pairFst z))) (pairSnd z))
  have old : fallback∈FP := mem_FP_comp
    (mem_FP_pair (mem_FP_comp (mem_FP_comp pairFst_mem_FP pairFst_mem_FP) pairFst_mem_FP)
      pairSnd_mem_FP) fp
  let H := fun z => if pair z (h z)∈proposals then h z else fallback z
  have valid : H∈FP := (test.comp (mem_FP_pair id_mem_FP u)).ite_mem_FP u old
  have yes (z) (on : pair z (h z)∈proposals) : pair z (H z)∈proposals := by
    rw [show H z=h z from ite_eq_left on]
    exact on
  refine ⟨H,valid,?_,?_⟩
  · intro p ok S b c
    let z := pair (session p S b) c
    by_cases on : pair z (h z)∈proposals
    · have good := proposal_iff.mp (yes z on)
      exact iff_of_true (fun g => good.1 (g _ good.2.1)) ⟨good.2.1,good.1⟩
    change _ ↔ Coast.Miss _ _ _ _ (H z)
    rw [show H z=fallback z from ite_eq_right on]
    simp only [fallback,z,session,pairFst_pair,pairSnd_pair,page_pack]
    exact audit p ok c
  rintro p S b c ⟨r,bad,g⟩
  let z := pair (session p S b) c
  have large : p.length≤z.length := by simp only [z,session,pack,pair_length];omega
  have existsOne : z∈polyExistsLang q proposals :=
    mem_polyExistsLang.mpr ⟨r,g.1.trans_le ((contract.bound p).trans
      (polynomial_eval_mono_nat q large)),proposal_iff.mpr ⟨bad,g⟩⟩
  exact proposal_iff.mp (yes z (pick z existsOne).2)

end
end CoastlineQ.Own.Cube.Bundle
#print axioms CoastlineQ.Own.Cube.Bundle.extendAt_fp
#print axioms CoastlineQ.Own.Cube.Bundle.recommend
