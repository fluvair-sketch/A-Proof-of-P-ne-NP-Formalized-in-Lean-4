import MiddleFP
import Complexitylib.Classes.NP.Verifier
import Complexitylib.Classes.P.Cobham.Internal

/-!
A source instance is a pair of (CNF, assignment prefix) and a public
question. The first projection is the set of live next branches. Only
this set plus the requested question is passed to the middle.
The compression is deliberately NOT assumed to be FP here.
-/
namespace Elevator.Middle
open Complexity Complexity.SAT
open PNP.PrefixLanguage (Live)
open scoped Classical
noncomputable section

def branch (q : W) (b : Bool) := Live (pairFst q) (pairSnd q++[b])
def possibilities (q : W) : State := (decide (branch q false),decide (branch q true))
def compress (z : W) := board (possibilities (pairFst z)) (pairSnd z)
def source : Language := {z | asks (compress z)}

theorem on_branch (q : W) (b : Bool) : allow (possibilities q) b=true ↔ branch q b := by
  cases b <;> simp [allow,possibilities]

theorem monotone (m n : State) (t : W) (incl : ∀ b, allow m b=true → allow n b=true) :
    asks (board m t) → asks (board n t) := by
  simp only [asks,fits,mode,taskAt,size,col,board,pairSnd_pair,state,pairFst_pair,decode_wire]
  rintro ⟨b,h,p⟩
  refine ⟨b,incl _ h,fun i hi => ?_⟩
  obtain ⟨a,u,v,w⟩ := p i hi
  exact ⟨a,incl _ u,v,w⟩

theorem board_fp {P Q : W → Prop} [DecidablePred P] [DecidablePred Q]
    (p : FPPred P) (q : FPPred Q) {f : W → W} (a : f∈FP) :
    (fun z => board (decide (P z),decide (Q z)) (f z))∈FP := by
  have u := Cobham.appendFn_mem_FP p.flag_mem_FP q.flag_mem_FP
  have e := mem_FP_pair u a
  exact e

theorem compress_fp (eq : P=NP) : compress∈FP := by
  have easy : PNP.PrefixLanguage.language∈P := eq.symm ▸ PNP.PrefixLanguage.mem_NP
  have test : FPPred (fun z => z∈PNP.PrefixLanguage.language) := exists_decisionFn_of_mem_P easy
  have b (d : Bool) : FPPred (fun z => branch (pairFst z) d) := by
    have f := mem_FP_comp pairFst_mem_FP pairFst_mem_FP
    have a := mem_FP_comp pairFst_mem_FP pairSnd_mem_FP
    have u := mem_FP_pair f (Cobham.appendFn_mem_FP a (constFn_mem_FP [d]))
    exact (test.comp u).of_iff fun _ => mem_pairLang_pair _ _ _
  exact board_fp (b false) (b true) pairSnd_mem_FP

theorem no_reread (q t : W) : compress (pair q t)=board (possibilities q) t := by
  rw [compress,pairFst_pair,pairSnd_pair]

theorem end_to_end (z : W) :
    z∈source ↔ (expand (compress z)).encode∈ThreeSAT.language :=
  (answer _).symm

theorem two_arms (q t : W) (b : Bool) :
    PNP.PrefixLanguage.Live (left (state (compress (pair q t)))).encode [b] ↔ branch q b := by
  rw [no_reread,board_state,left_bit,on_branch]

def cert (q : W) (b : Bool) (w : W) :=
  ThreeSAT.Witness (pairFst q) w ∧ pairSnd q++[b] <+: w

def candidate (q w : W) : State :=
  (decide (cert q false (pairFst w)),decide (cert q true (pairSnd w)))
def trial (z : W) :=
  board (candidate (pairFst (pairFst z)) (pairSnd z)) (pairSnd (pairFst z))

theorem safe (q w : W) (b : Bool) : allow (candidate q w) b=true → allow (possibilities q) b=true := by
  rw [on_branch]
  cases b
  · intro h
    have ok : cert q false (pairFst w) := of_decide_eq_true (p:=cert q false (pairFst w)) h
    exact ⟨_,ok⟩
  · intro h
    have ok : cert q true (pairSnd w) := of_decide_eq_true (p:=cert q true (pairSnd w)) h
    exact ⟨_,ok⟩

theorem enough (q : W) : ∃ w : W, w.length ≤ 3*q.length+5 ∧ candidate q w=possibilities q := by
  have part (b : Bool) : ∃ t : W, t.length≤q.length+1 ∧ (cert q b t ↔ branch q b) := by
    by_cases h : branch q b
    · obtain ⟨t,v,p⟩ := h
      exact ⟨t,(ThreeSAT.witness_length_le _ _ v).trans (Nat.succ_le_succ (pairFst_length_le q)),
        fun z => ⟨_,z⟩,fun _ => ⟨v,p⟩⟩
    · exact ⟨[],by simp,fun t => ⟨_,t⟩,fun h' => (h h').elim⟩
  obtain ⟨u,hu,e⟩ := part false
  obtain ⟨v,hv,g⟩ := part true
  refine ⟨pair u v,by rw [pair_length];omega,?_⟩
  simp only [candidate,possibilities,pairFst_pair,pairSnd_pair,decide_eq_decide.mpr e,decide_eq_decide.mpr g]

theorem word_eq {a b : W → W} (pa : a∈FP) (pb : b∈FP) : FPPred fun z => a z=b z := by
  have h : ∀ z, (Cobham.eqFlag (a z) (b z)).length ≤ 1 := by
    intro z;rcases Cobham.eqFlag_flag (a z) (b z) with e|e <;> simp [e]
  exact (FPPred.of_bounded_key (eqFlagFn_mem_FP pa pb) h (fun s => s=[true])).of_iff
    fun _ => Cobham.eqFlag_eq_true_iff _ _

theorem cert_fp {q w : W → W} (hq : q∈FP) (hw : w∈FP) (b : Bool) :
    FPPred (fun z => cert (q z) b (w z)) := by
  have sx := mem_FP_comp hq pairFst_mem_FP
  have pre := Cobham.appendFn_mem_FP (mem_FP_comp hq pairSnd_mem_FP) (constFn_mem_FP [b])
  have sat : FPPred (fun z => z∈pairLang ThreeSAT.Witness) :=
    exists_decisionFn_of_mem_P ThreeSAT.pairLang_witness_mem_P
  have eq := word_eq pre (take_mem_FP hw (UnaryFn.length pre))
  exact ((sat.comp (mem_FP_pair sx hw)).and eq).of_iff fun _ =>
    and_congr (mem_pairLang_pair _ _ _) List.prefix_iff_eq_take.symm

theorem trial_fp : trial∈FP := by
  have q := mem_FP_comp pairFst_mem_FP pairFst_mem_FP
  have w := mem_FP_comp pairSnd_mem_FP pairFst_mem_FP
  have t := mem_FP_comp pairSnd_mem_FP pairSnd_mem_FP
  have a := mem_FP_comp pairFst_mem_FP pairSnd_mem_FP
  exact board_fp (cert_fp q w false) (cert_fp q t true) a

theorem source_np : source∈NP := by
  let V : Language := {u | (pairSnd u).length≤3*(pairFst u).length+5 ∧ asks (trial u)}
  have b := FPPred.le (UnaryFn.length pairSnd_mem_FP)
    (((UnaryFn.const 3).mul (UnaryFn.length pairFst_mem_FP)).add (UnaryFn.const 5))
  have good : V∈P := FPPred.mem_P (b.and (test_fp.comp trial_fp))
  apply mem_NP_of_poly_witness (Polynomial.C 3 * Polynomial.X + Polynomial.C 5) good
  · intro x y h
    change (pairSnd (pair x y)).length≤3*(pairFst (pair x y)).length+5 ∧ asks (trial (pair x y)) at h
    simpa only [pairFst_pair,pairSnd_pair,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
      Polynomial.eval_X] using h.1
  · intro z
    simp only [source,V,Set.mem_ofPred_eq,compress,trial,pairFst_pair,pairSnd_pair]
    constructor
    · intro sat
      obtain ⟨w,l,e⟩ := enough (pairFst z)
      have le := Nat.mul_le_mul_left 3 (pairFst_length_le z)
      refine ⟨w,by omega,?_⟩
      rw [e];exact sat
    · rintro ⟨w,_,sat⟩
      exact monotone _ _ _ (safe _ _) sat

end
end Elevator.Middle
#print axioms Elevator.Middle.compress_fp
#print axioms Elevator.Middle.end_to_end
#print axioms Elevator.Middle.two_arms
#print axioms Elevator.Middle.source_np
