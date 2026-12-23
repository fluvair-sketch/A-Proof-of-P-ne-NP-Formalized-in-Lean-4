import VLWireCeiling
import Complexitylib.Classes.P.Range
import Complexitylib.Classes.P.BoundedQuant

/-!
A control on the *same* public words. Try the words obtained by
reading every 14th bit at each offset. Emit the first accepted word
(or a deterministic fallback), then check it. This is one actual FP
program across all lengths, independent of any class collapse.
-/
namespace VerifierLift.Control
noncomputable section
open scoped Classical
open Complexity Complexity.SAT
open Source (Word)
open VerifierLift.Tables
variable {q L : ℕ}

def letter (x : Word) (i j : ℕ) := Assignment.get x (14*(i+j))
def read (x : Word) (i : ℕ) := (List.range x.length).map (letter x i)
def readAt (z : Word) := read (pairFst z) (pairSnd z).length
def hit (z : Word) := ThreeSAT.Witness (pairFst z) (readAt z)
def packIndex (x : Word) (i : ℕ) := pair x (List.replicate i true)
def cursor (x : Word) := (List.range (x.length+1)).findIdx
    (fun i => decide (hit (packIndex x i)))
def guess (x : Word) := read x (cursor x)
def easy : Language := {x | ThreeSAT.Witness x (guess x)}
def allow (x w : Word) := x ∈ easy ∧ ThreeSAT.Witness x w
def feasible (x : Word) (w : Source.Domain x) := allow x w.val

theorem read_fp : readAt ∈ FP := by
  have idx := (UnaryFn.const 14).mul (UnaryFn.index.lift.add UnaryFn.index)
  have get := getBit_mem_FP (mem_FP_comp pairFst_mem_FP pairFst_mem_FP) idx
  unfold readAt read
  apply bitwise_mem_FP (UnaryFn.length pairFst_mem_FP).mem_FP get
  intro x i
  simp only [Function.comp_apply,pairFst_pair,pairSnd_pair,List.length_replicate,letter,Assignment.get]

theorem hit_fp : FPPred hit := by
  have verify : FPPred (fun z => z ∈ pairLang ThreeSAT.Witness) :=
    exists_decisionFn_of_mem_P ThreeSAT.pairLang_witness_mem_P
  exact (verify.comp (mem_FP_pair pairFst_mem_FP read_fp)).of_iff
    fun _ => mem_pairLang_pair _ _ _

theorem cursor_fp : UnaryFn cursor :=
  ((UnaryFn.length id_mem_FP).add (UnaryFn.const 1)).find hit_fp

theorem guess_fp : guess ∈ FP := by
  apply mem_FP_of_eq (mem_FP_comp (mem_FP_pair id_mem_FP cursor_fp.mem_FP) read_fp)
  intro x
  simp only [Function.comp_apply,readAt,pairFst_pair,pairSnd_pair,
    id_eq,List.length_replicate,guess]

theorem easy_P : easy ∈ P := by
  have eq : easy = (fun x => pair x (guess x)) ⁻¹' pairLang ThreeSAT.Witness :=
    Set.ext fun x => (mem_pairLang_pair ThreeSAT.Witness x (guess x)).symm
  rw [eq]
  exact mem_P_preimage (mem_FP_pair id_mem_FP guess_fp) ThreeSAT.pairLang_witness_mem_P

theorem verified_P : pairLang allow ∈ P := by
  have he : FPPred (fun x => x ∈ easy) := exists_decisionFn_of_mem_P easy_P
  have hw : FPPred (fun x => x ∈ pairLang ThreeSAT.Witness) :=
    exists_decisionFn_of_mem_P ThreeSAT.pairLang_witness_mem_P
  apply FPPred.mem_P
  apply ((he.comp pairFst_mem_FP).and hw).of_iff
  intro x
  constructor
  · rintro ⟨a,φ,w,rfl,h⟩
    rw [pairFst_pair] at a
    exact ⟨φ,w,rfl,a,h⟩
  · rintro ⟨φ,w,rfl,a,h⟩
    exact ⟨by simpa only [pairFst_pair] using a,⟨φ,w,rfl,h⟩⟩

theorem success {x : Word} {i : ℕ} (hi : i ≤ x.length)
    (ok : ThreeSAT.Witness x (read x i)) : x ∈ easy := by
  let t := fun j => decide (hit (packIndex x j))
  have good (j) : t j = true ↔ ThreeSAT.Witness x (read x j) := by
    simp only [t,decide_eq_true_eq,hit,packIndex,readAt,pairFst_pair,pairSnd_pair,List.length_replicate]
  have existsOne : ∃ j ∈ List.range (x.length+1), t j = true :=
    ⟨i,List.mem_range.mpr (Nat.lt_succ_of_le hi),(good i).mpr ok⟩
  have lt := List.findIdx_lt_length_of_exists existsOne
  have h := List.findIdx_getElem (w:=lt)
  rw [List.getElem_range] at h
  exact (good (cursor x)).mp h

theorem sound {x : Word} (h : x ∈ easy) : x ∈ ThreeSAT.language :=
  (ThreeSAT.mem_language_iff_witness _).mpr ⟨guess x,h⟩

theorem all_words (x : Word) : (∃ w, feasible x w) ↔ x ∈ easy := by
  constructor
  · exact fun ⟨_,h⟩ => h.1
  · intro ok
    have len := ThreeSAT.witness_length_le x (guess x) ok
    exact ⟨⟨guess x,mem_keySet.mpr ⟨len,trivial⟩⟩,ok,ok⟩

theorem values (x : Word) :
    optimum (feasible x) = (if x ∈ easy then 20 else 19) ∧
    optimum (fun _ : Unit => allow x (guess x)) = optimum (feasible x) := by
  have a : optimum (feasible x) = (if x ∈ easy then 20 else 19) := by
    rw [optimum,flag,all_words];split <;> rfl
  refine ⟨a,?_⟩
  rw [a]
  by_cases h : x ∈ easy
  · have ok : allow x (guess x) := ⟨h,h⟩
    simp [optimum,flag,h,ok]
  · have no : ¬allow x (guess x) := fun hw => h hw.1
    simp [optimum,flag,h,no]

def atTop (q : ℕ) : Language := {x | ∀ k, Pay (tensor (feasible x)) q k → 20*q ≤ k}

theorem solved (hq : 15 ≤ q) :
    atTop q = easy ∧ atTop q ∈ P ∧ guess ∈ FP ∧
    ∀ x, ∃ k, IsLeast {j | Pay (tensor (feasible x)) q j} k ∧
      IsLeast {j | Pay (tensor (fun _ : Unit => allow x (guess x))) q j} k := by
  have eq : atTop q = easy := by
    ext x
    have opt := exact_price (feasible x) hq
    rw [(values x).1] at opt
    constructor
    · intro high
      by_contra no
      rw [ite_eq_right no] at opt
      have := high _ opt.1
      omega
    · intro yes k pay
      rw [ite_eq_left yes,Nat.mul_comm q] at opt
      exact opt.2 pay
  refine ⟨eq,by rw [eq];exact easy_P,guess_fp,fun x =>
    ⟨_,exact_price (feasible x) hq,?_⟩⟩
  rw [← (values x).2]
  exact exact_price _ hq

end
end VerifierLift.Control
