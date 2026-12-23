import CheckedMenu
import Complexitylib.Classes.P.Iterate

/-! # One growing prefix, with the entire starting query still available

Preserving a source *limit* does not entitle one to read the finite
root on the later prefix. We therefore keep a literal packed copy and
charge it in an ordinary polynomial-time computation.
-/
namespace CarryRoot
open Complexity LivePairs FixedTests LiveFork CheckedMenu
open Complexity.SAT.ThreeSAT (Witness)
open scoped Classical
noncomputable section

def node (q : Query) (p : List Bool) : Query := (packed q,p)
def direct (z : List Bool) := pair (pairFst (pairFst z)) (pairSnd z)

theorem direct_fp : direct ∈ FP :=
  mem_FP_pair (mem_FP_comp pairFst_mem_FP pairFst_mem_FP) pairSnd_mem_FP

theorem recover (q : Query) (p : List Bool) : direct (packed (node q p))=pair q.1 p := by
  simp [direct,node,packed,pairFst_pair,pairSnd_pair]

def correct (q : Query) (H : Language) :=
  ∀ p : List Bool, q.2 <+: p → ∀ b : Bool, Forced (q.1,p) b →
    (packed (node q p) ∈ H ↔ b=true)

def step (H : Language) (z : List Bool) :=
  if direct z ∈ pairLang Witness then z else z++[decide (z ∈ H)]

theorem step_fp {H : Language} (hp : H ∈ P) : step H ∈ FP := by
  have done : FPPred (fun z => z ∈ pairLang Witness) :=
    exists_decisionFn_of_mem_P SAT.ThreeSAT.pairLang_witness_mem_P
  have query : FPPred (fun z => z ∈ H) := exists_decisionFn_of_mem_P hp
  exact (done.comp direct_fp).ite_mem_FP id_mem_FP (Cobham.appendFn_mem_FP id_mem_FP query.flag_mem_FP)

theorem bounded (H : Language) (z : List Bool) : (step H z).length ≤ z.length+1 := by
  unfold step;split <;> simp

def search (H : Language) (z : List Bool) :=
  pairSnd ((step H)^[(pairFst z).length+1] (pair z (pairSnd z)))

theorem search_fp {H : Language} (hp : H ∈ P) : search H ∈ FP := by
  have ruler := ((UnaryFn.length pairFst_mem_FP).add (UnaryFn.const 1)).mem_FP
  have loop := iterate_mem_FP_of_step_le (step_fp hp) (mem_FP_pair id_mem_FP pairSnd_mem_FP) ruler 1
    (fun z n _ => by rw [Function.iterate_succ_apply']; exact bounded _ _)
  refine mem_FP_of_eq (mem_FP_comp loop pairSnd_mem_FP) fun z => ?_
  change pairSnd ((step H)^[(List.replicate ((pairFst z).length+1) true).length] (pair z (pairSnd z))) = _
  rw [List.length_replicate];rfl

/-- A wrong step from a live nonterminal parent forces the opposite bit. -/
theorem next_live {q : Query} {H : Language} (c : correct q H) {p : List Bool}
    (h : q.2 <+: p) (live : yes (q.1,p)) (openQ : ¬Witness q.1 p) :
    yes (child (q.1,p) (decide (packed (node q p) ∈ H))) := by
  let i := decide (packed (node q p) ∈ H)
  change yes (child (q.1,p) i)
  by_contra no
  have f := Branches.missing live openQ no
  have bad : i=true ↔ (!i)=true := (decide_eq_true_iff (p:=packed (node q p) ∈ H)).trans (c p h _ f)
  cases i <;> simp at bad

theorem finish {q : Query} {H : Language} (c : correct q H) (n : ℕ)
    (p : List Bool) (h : q.2 <+: p) (live : yes (q.1,p))
    (budget : q.1.length+1 ≤ p.length+n) :
    Follow.Ext q (pairSnd ((step H)^[n] (packed (node q p)))) := by
  induction n generalizing p with
  | zero =>
    rw [Function.iterate_zero_apply,packed,pairSnd_pair]
    refine ⟨?_,h⟩
    change PNP.PrefixLanguage.Live q.1 p at live
    obtain ⟨w,hw,t,rfl⟩ := live
    have le := SAT.ThreeSAT.witness_length_le _ _ hw
    rw [List.length_append] at le
    have e : t=[] := List.length_eq_zero_iff.mp (by omega)
    simpa [e,node] using hw
  | succ n ih =>
    by_cases trueNow : Witness q.1 p
    · have ok : direct (packed (node q p)) ∈ pairLang Witness := by
        rw [recover,mem_pairLang_pair];exact trueNow
      have eq : step H (packed (node q p)) = packed (node q p) := ite_eq_left ok
      rw [Function.iterate_fixed eq,packed,pairSnd_pair]
      exact ⟨trueNow,h⟩
    · let b := decide (packed (node q p) ∈ H)
      have nOK : direct (packed (node q p)) ∉ pairLang Witness := by
        rw [recover,mem_pairLang_pair];exact trueNow
      have moved : step H (packed (node q p))=packed (node q (p++[b])) := by
        rw [step,ite_eq_right nOK];exact List.append_assoc _ _ _
      rw [Function.iterate_succ_apply,moved]
      apply ih _ (h.trans (List.prefix_append _ _)) (next_live c h live trueNow)
      simp only [List.length_append,List.length_singleton];omega

def solver (H : Language) (hp : H ∈ P) : Program := ⟨search H,search_fp hp⟩

theorem wins (H : Language) (hp : H ∈ P) (q : Query) (live : yes q) (c : correct q H) :
    good (solver H hp) q := by
  change Follow.Ext q (search H (pair q.1 q.2))
  rw [search,pairFst_pair,pairSnd_pair]
  exact finish c _ _ List.prefix_rfl live (by omega)
end
end CarryRoot
