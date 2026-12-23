import OwnSharp
import ShoreBoundary
import ThirdNet

/-! The vertical side of the manuscript's black point. The verifier is literally the original width-restricted Q worker. Under the collapse assumption one program returns a shortest full code whenever any code within its polynomial search radius exists. No cubic bound is built into 'shortest'. -/
namespace KnotRoundTrip.Next.Crossing
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open CoastlineQ CoastlineQ.Own
open Coast.Native (Bits)
open scoped Classical
noncomputable section
variable {p c y r x z : Bits} {i j k a n t u : ℕ} {M : TM j} {T : ℕ → ℕ}

open BarrierRoundTrip
def Full (p c : Bits) := p∈Shore.dom ∧ Coast.Good Shore.body Shore.width p c
def shortest (p c : Bits) := Full p c ∧ ∀ v, Full p v → c.length≤v.length
def valid : Language := {z | Full (pairFst z) (pairSnd z)}
def good : Language := {z | shortest (pairFst z) (pairSnd z)}
theorem level (e : Complexity.P=Complexity.NP) : valid∈Complexity.P := by
  obtain ⟨q,d⟩ := Shore.contract
  have w : polyForallLang q Shore.body ∈ Complexity.P := by
    have b : PiP 1=Complexity.P := by rw [PiP,collapse_levels e,complClass_P]
    rw [←b,PiP_one]
    exact ⟨q,_,d.cheap,rfl⟩
  have eq : valid={z | pair (pairFst z) (pairSnd z)∈polyForallLang q Shore.body} := by
    ext z
    simp only [valid,Full,Set.mem_ofPred_eq,←Coast.packet d,CoastlineQ.Pass,mem_polyForallLang,
      Set.mem_compl_iff,not_not]
  rw [eq]
  exact mem_P_preimage (mem_FP_pair pairFst_mem_FP pairSnd_mem_FP) w

def improve : Language := {z |
  (pairSnd z).length < (pairSnd (pairFst z)).length ∧
  Full (pairFst (pairFst z)) (pairSnd z)}
theorem improvement (e : Complexity.P=Complexity.NP) : improve∈Complexity.P := by
  have u : FPPred (fun z => z∈valid) := exists_decisionFn_of_mem_P (level e)
  have t := u.comp (mem_FP_pair (mem_FP_comp pairFst_mem_FP pairFst_mem_FP) pairSnd_mem_FP)
  have l := FPPred.le ((UnaryFn.length pairSnd_mem_FP).add (UnaryFn.const 1))
    (UnaryFn.length (mem_FP_comp pairFst_mem_FP pairSnd_mem_FP))
  apply FPPred.mem_P
  exact (l.and t).of_iff fun z => by
    simp only [Function.comp_apply,improve,valid,Set.mem_ofPred_eq,pairFst_pair,pairSnd_pair]
    rfl

theorem least_test (e : Complexity.P=Complexity.NP) : good∈Complexity.P := by
  have yes : FPPred (fun z => z∈valid) := exists_decisionFn_of_mem_P (level e)
  have k : polyExistsLang Polynomial.X improve∈Complexity.P :=
    e.symm ▸ exists_bound _ (improvement e)
  have w : FPPred (fun z => z∈polyExistsLang Polynomial.X improve) := exists_decisionFn_of_mem_P k
  apply FPPred.mem_P
  refine (yes.and w.not).of_iff fun z => ?_
  simp only [valid,good,shortest,Set.mem_ofPred_eq,mem_polyExistsLang,improve,
    pairFst_pair,pairSnd_pair,Polynomial.eval_X]
  apply and_congr_right
  intro _
  constructor
  · intro a b c
    exact le_of_not_gt (fun v => a ⟨b,v.le.trans (pairSnd_length_le z),v,c⟩)
  rintro t ⟨c,_,l,f⟩;exact Nat.not_le_of_lt l (t _ f)

theorem least (h : Full p c) : ∃ v, shortest p v := by
  have s : ∃ n, ∃ v, Full p v ∧ v.length=n := ⟨_,_,h,rfl⟩
  obtain ⟨v,a,b⟩ := Nat.find_spec s
  exact ⟨v,a,fun w u => b.trans_le (Nat.find_min' s ⟨w,u,rfl⟩)⟩
theorem uniform (e : Complexity.P=Complexity.NP) (q : Polynomial ℕ) :
    ∃ F∈FP, ∀ p c, Full p c → c.length≤q.eval p.length → shortest p (F p) := by
  obtain ⟨F,f,u⟩ := ReturnSearch.selector e q (least_test e)
  refine ⟨F,f,fun p c h l => ?_⟩
  obtain ⟨v,r⟩ := least h
  have a : p∈polyExistsLang q good :=
    mem_polyExistsLang.mpr ⟨v,(r.2 c h).trans l,by
      simp only [good,Set.mem_ofPred_eq,pairFst_pair,pairSnd_pair];exact r⟩
  have g := (u p a).2
  simp only [good,Set.mem_ofPred_eq,pairFst_pair,pairSnd_pair] at g
  exact g
theorem charge (h : shortest p c) : p∈Shore.Q ↔ c.length≤p.length^3 := by
  rw [Shore.original]
  exact ⟨fun ⟨v,w,l,r⟩ => (h.2 w ⟨v,r⟩).trans l,fun l => ⟨h.1.1,_,l,h.1.2⟩⟩

end
end KnotRoundTrip.Next.Crossing
