import CrossingJump

/-! One FP selector for an entire supplied list of original rows. The input is a canonical packet, a unary count and a flat list of fixed-width rows. No selector may be replaced after seeing the answer. -/
namespace KnotRoundTrip.Next.Feedback
open scoped Classical
noncomputable section

namespace Native
open Complexity Complexity.TM
open BarrierRoundTrip
open PNPBlueprint.FixedAlternation.NativeSafety
abbrev W := List Bool
variable {p c r x y : W} {A R : W → W} {i j w n : ℕ} {S : List W}

def pack (p : W) (s : List W) := pair p (pair (List.replicate s.length true) s.flatten)
def row (w : ℕ) (v : W) (i : ℕ) := (v.drop (i*w)).take w
def demand (p c r : W) := pair (pair p c) r∈Shore.body
def agrees (p c : W) (s : List W) :=
  c.length≤p.length^3 ∧ ∀ r∈s, demand p c r
def widthOK (p : W) (s : List W) := ∀ r∈s, r.length=Shore.width p

theorem flatten_row (h : ∀ r∈S, r.length=w) (l : i<S.length) :
    row w S.flatten i=S[i] := by
  induction S generalizing i with
  | nil => simp at l
  | cons r s ih =>
    have len := h _ (List.mem_cons_self ..)
    cases i with
    | zero =>
      rw [row,List.flatten_cons,zero_mul,List.drop_zero,List.take_left' len]
      rfl
    | succ i =>
      have b := ih (fun t m => h _ (List.mem_cons_of_mem _ m)) (by simpa using l)
      rw [row,List.flatten_cons,Nat.succ_mul,Nat.add_comm,←len,←List.drop_drop,
        List.drop_left,len]
      exact b

def test (p v c : W) (k : ℕ) :=
  c.length≤p.length^3 ∧
    ∀ i<k, demand p c (row (Shore.width p) v i)
def body : Language := {z | test (pairFst (pairFst z)) (pairSnd (pairSnd (pairFst z)))
  (pairSnd z) (pairFst (pairSnd (pairFst z))).length}
theorem check (h : widthOK p S) :
    pair (pack p S) c∈body ↔ agrees p c S := by
  simp only [pack,body,Set.mem_ofPred_eq,pairFst_pair,pairSnd_pair,List.length_replicate,test,agrees]
  apply and_congr_right
  intro _
  constructor
  · intro k y l
    obtain ⟨i,t,rfl⟩ := List.mem_iff_getElem.mp l
    simpa only [flatten_row h t] using k i t
  intro a i l
  rw [flatten_row h l]
  exact a _ (List.getElem_mem _)

theorem test_fp {P V C : W → W} {K : W → ℕ} (g : P∈FP) (v : V∈FP)
    (c : C∈FP) (k : UnaryFn K) : FPPred (fun z => test (P z) (V z) (C z) (K z)) := by
  have w : UnaryFn (fun z => Shore.width (P z)) :=
    (uniformCompactRowLength_unary 2).comp g
  have u := w.comp pairFst_mem_FP
  have f := take_mem_FP (drop_mem_FP (mem_FP_comp pairFst_mem_FP v)
    (UnaryFn.index.mul u)) u
  obtain ⟨_,d⟩ := Shore.contract
  have judge : FPPred (fun x => x∈Shore.body) := exists_decisionFn_of_mem_P d.cheap
  have each := judge.comp (mem_FP_pair (mem_FP_comp pairFst_mem_FP (mem_FP_pair g c)) f)
  have d₀ := UnaryFn.length g
  have cube : UnaryFn (fun z => (P z).length^3) := by
    simp only [pow_succ,pow_zero,one_mul]
    exact (d₀.mul d₀).mul d₀
  have rate := FPPred.le (UnaryFn.length c) cube
  refine (rate.and (FPPred.forall_lt k each)).of_iff fun z => ?_
  simp only [test,Function.comp_apply,pairFst_pair,pairSnd_pair,List.length_replicate]
  rfl

theorem cheap : body∈Complexity.P :=
  (test_fp (mem_FP_comp pairFst_mem_FP pairFst_mem_FP)
    (mem_FP_comp (mem_FP_comp pairFst_mem_FP pairSnd_mem_FP) pairSnd_mem_FP)
    pairSnd_mem_FP (UnaryFn.length (mem_FP_comp (mem_FP_comp pairFst_mem_FP pairSnd_mem_FP)
      pairFst_mem_FP))).mem_P

def print (A : W → W) (p : W) (s : List W) := A (pack p s)
def chooses (A : W → W) := ∀ p s, widthOK p s → (∃ c, agrees p c s) → agrees p (print A p s) s
theorem uniform (e : Complexity.P=Complexity.NP) : ∃ A∈FP, chooses A := by
  obtain ⟨G,h,q⟩ := ReturnSearch.selector e (Polynomial.X^3) cheap
  refine ⟨G,h,fun p s u ⟨c,d⟩ => ?_⟩
  have b : pack p s ∈ polyExistsLang (Polynomial.X^3) body := by
    apply mem_polyExistsLang.mpr
    refine ⟨c,?_,(check u).mpr d⟩
    rw [Polynomial.eval_pow,Polynomial.eval_X]
    exact d.1.trans (Nat.pow_le_pow_left (by simp [pack,pair_length];omega : p.length ≤ (pack p s).length) _)
  exact (check u).mp (q _ b).2

end Native

end
end KnotRoundTrip.Next.Feedback
