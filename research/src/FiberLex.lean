import CutConclusion
import Mathlib.Data.List.Lex

/-! Give the old real-address compiler an NP test with exactly one
negative address. We use the lexicographic maximum only in the proof;
the compiler never computes the maximum. -/
namespace BarrierRoundTrip.Thread
open Complexity
open Shores (SAT3 span repeated payload side)
open Stars (W)
open scoped Classical
noncomputable section

def flip : W → W
  | [] => []
  | b::u => (!b)::u

theorem twice (a : W) : flip (flip a) = a := by cases a <;> simp [flip]
theorem free {a : W} (pos : 0 < a.length) : flip a ≠ a := by
  rcases a with _|⟨b,u⟩
  · contradiction
  cases b <;> simp [flip]

@[simp] theorem len_flip (a : W) : (flip a).length = a.length := by cases a <;> rfl
@[simp] theorem carry (a : W) : payload (flip a) = payload a := by cases a <;> rfl
theorem side_flip {a : W} (pos : 0 < a.length) : side (flip a) = !side a := by
  cases a
  · contradiction
  · rfl

def verifies (x a : W) := SAT.ThreeSAT.Witness x (payload a)
def candidate (x a : W) := a.length = span x ∧
  (a = repeated x false ∨ side a = true ∧ verifies x a)

def best (x a : W) := candidate x a ∧ ∀ b, candidate x b → b ≤ a

theorem fallback (x : W) : candidate x (repeated x false) :=
  ⟨List.length_replicate, Or.inl rfl⟩

theorem max_unique (x : W) : ∃! a, best x a := by
  let s := keySet (span x) (candidate x)
  have mem (a) : a ∈ s ↔ candidate x a := by
    simp only [s,mem_keySet]
    exact ⟨And.right,fun ok => ⟨ok.1.le,ok⟩⟩
  have ne : s.Nonempty := ⟨_,(mem _).mpr (fallback x)⟩
  have hi := (mem _).mp (Finset.max'_mem s ne)
  have high : ∀ b, candidate x b → b ≤ s.max' ne :=
    fun b hb => Finset.le_max' s b ((mem _).mpr hb)
  exact ⟨_,⟨hi,high⟩,fun b hb => le_antisymm (high b hb.1) (hb.2 _ hi)⟩

theorem preferred {a b : W} (l : side a = false) (r : side b = true)
    (pos : 0 < a.length) : a < b := by
  rcases a with _|⟨i,a⟩
  · contradiction
  rcases b with _|⟨j,b⟩
  · exact (Bool.false_ne_true r).elim
  change i = false at l
  change j = true at r
  subst i
  subst j
  exact List.Lex.rel (by decide)

theorem answer {x a : W} (win : best x a) :
    (side a = true ↔ x ∈ SAT3) ∧ (verifies x a ↔ x ∈ SAT3) := by
  have check (h : side a=true) : verifies x a := by
    rcases win.1.2 with eq|both
    · rw [eq,Shores.repeated_side] at h;contradiction
    · exact both.2
  have sound (h : verifies x a) : x ∈ SAT3 :=
    (SAT.ThreeSAT.mem_language_iff_witness x).mpr ⟨_,h⟩
  have yes (h : x ∈ SAT3) : side a = true := by
    obtain ⟨b,len,on,ok⟩ := Shores.true_address h
    have le := win.2 b ⟨len,Or.inr ⟨on,ok⟩⟩
    cases e : side a
    · exact (not_lt_of_ge le (preferred e on (by rw [win.1.1,span];omega))).elim
    · rfl
  exact ⟨⟨fun h => sound (check h),yes⟩,⟨sound,fun h => check (yes h)⟩⟩

theorem verifies_fp {x a : W → W} (hx : x ∈ FP) (ha : a ∈ FP) :
    FPPred (fun t => verifies (x t) (a t)) := by
  have read : FPPred (fun t => t ∈ pairLang SAT.ThreeSAT.Witness) :=
    exists_decisionFn_of_mem_P SAT.ThreeSAT.pairLang_witness_mem_P
  have u := mem_FP_comp (drop_mem_FP ha (UnaryFn.const 1)) pairFst_mem_FP
  exact (read.comp (mem_FP_pair hx u)).of_iff fun _ => mem_pairLang_pair _ _ _

theorem candidate_fp {x a : W → W} (hx : x ∈ FP) (ha : a ∈ FP) :
    FPPred (fun z => candidate (x z) (a z)) := by
  have len := FPPred.eq (UnaryFn.length ha) (Shores.span_fp.comp hx)
  have zero := Board.eq_fp ha (mem_FP_comp hx (Shores.repeated_fp false))
  exact len.and (zero.or ((Shores.side_fp ha).and (verifies_fp hx ha)))

private theorem split {a b : W} (len : a.length=b.length) (lt : a < b) :
    ∃ p u v : W, a=p++false::u ∧ b=p++true::v := by
  change List.Lex (· < ·) a b at lt
  induction lt with
  | nil => simp at len
  | @rel i a j b h =>
    have eq : i=false ∧ j=true :=
      (by decide : ∀ i j : Bool, i < j → i=false ∧ j=true) i j h
    exact ⟨[],a,b,by simp [eq.1],by simp [eq.2]⟩
  | @cons i a b _ ih =>
    obtain ⟨p,u,v,rfl,rfl⟩ := ih (by simpa using len)
    exact ⟨i::p,u,v,rfl,rfl⟩

def leading (a b : W) := a.length=b.length ∧
  b[CodeWindows.diff a b]?.getD false = true

private theorem reverse_diff (p u v : W) :
    CodeWindows.diff (p++true::u) (p++false::v) = p.length := by
  unfold CodeWindows.diff
  apply (List.findIdx_eq (show p.length < (List.range (p ++ true::u).length).length by
    simp)).mpr
  constructor
  · simp
  · intro j lt
    rw [List.getElem_range,List.getElem?_append_left lt,List.getElem?_append_left lt]
    simp

theorem leading_iff (a b : W) (len : a.length=b.length) : leading a b ↔ a<b := by
  rw [leading,and_iff_right len]
  rcases lt_trichotomy a b with lt|rfl|gt
  · obtain ⟨p,u,v,rfl,rfl⟩ := split len lt
    rw [CodeWindows.diff_at]
    simp [lt]
  · have eq : CodeWindows.diff a a = a.length := by
      have none (l : List ℕ) : l.findIdx (fun _ => false) = l.length := by
        induction l with
        | nil => rfl
        | cons j js ih => simp [List.findIdx_cons,ih]
      simp [CodeWindows.diff,none]
    simp [eq]
  · obtain ⟨p,u,v,rfl,rfl⟩ := split len.symm gt
    rw [reverse_diff]
    simp [not_lt_of_ge gt.le]

theorem leading_fp {a b : W → W} (ha : a ∈ FP) (hb : b ∈ FP) :
    FPPred (fun z => leading (a z) (b z)) :=
  (FPPred.eq (UnaryFn.length ha) (UnaryFn.length hb)).and
    (FPPred.getBit hb (CodeWindows.diff_fp ha hb))

end
end BarrierRoundTrip.Thread

#print axioms BarrierRoundTrip.Thread.max_unique
#print axioms BarrierRoundTrip.Thread.answer
#print axioms BarrierRoundTrip.Thread.leading_iff
#print axioms BarrierRoundTrip.Thread.leading_fp
