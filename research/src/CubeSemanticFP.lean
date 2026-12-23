import CubeSemantic

/-! One program for all pages and all semantic omissions.  The input
is just the pair (page, exceptional row). In particular the list of
an exponential core is absent. The price is computed from the page. -/
namespace KnotRoundTrip.Next.Saturation.Semantic
open Complexity BarrierRoundTrip Feedback.Native
open PNPBlueprint.FixedAlternation.NativeSafety
open scoped Classical
noncomputable section
variable {p x y z c : W} {q : Polynomial ℕ}

def probe (p x c r d : W) :=
  c.length≤p.length^3 ∧
    ((r.length=Shore.width p ∧ ¬demand p c r) ∧ d.length≤p.length^3 →
      (demand p d x ↔ demand p d r))

def judge : Language := {z |
  probe (pairFst (pairFst (pairFst z))) (pairSnd (pairFst (pairFst z)))
    (pairSnd (pairFst z)) (pairFst (pairSnd z)) (pairSnd (pairSnd z))}

private theorem cube_bound {f : W → W} (fp : f∈FP) :
    UnaryFn (fun s => (f s).length^3) := by
  have l := UnaryFn.length fp
  simp only [pow_succ,pow_zero,one_mul]
  exact (l.mul l).mul l

private theorem ask {f c r : W → W} (u : f∈FP) (v : c∈FP) (w : r∈FP) :
    FPPred (fun z => demand (f z) (c z) (r z)) := by
  obtain ⟨_,h⟩ := Shore.contract
  have ok : FPPred (fun z => z∈Shore.body) := exists_decisionFn_of_mem_P h.cheap
  exact ok.comp (mem_FP_pair (mem_FP_pair u v) w)

private theorem logic (A B C D : Prop) :
    (A ∧ (¬ B ∨ (C ∧ D ∨ ¬ C ∧ ¬ D))) ↔ (A ∧ (B → (C ↔ D))) := by tauto

set_option maxHeartbeats 800000 in
theorem poly : judge∈Complexity.P := by
  have head := mem_FP_comp pairFst_mem_FP pairFst_mem_FP
  have page := mem_FP_comp head pairFst_mem_FP
  have row := mem_FP_comp head pairSnd_mem_FP
  have code := mem_FP_comp pairFst_mem_FP pairSnd_mem_FP
  have r := mem_FP_comp pairSnd_mem_FP pairFst_mem_FP
  have d := mem_FP_comp pairSnd_mem_FP pairSnd_mem_FP
  have cap := cube_bound page
  have fit := FPPred.le (UnaryFn.length code) cap
  have width := FPPred.eq (UnaryFn.length r) ((uniformCompactRowLength_unary 2).comp page)
  have use := (width.and (ask page code r).not).and (FPPred.le (UnaryFn.length d) cap)
  have a := ask page d row
  have b := ask page d r
  have same := (a.and b).or (a.not.and b.not)
  apply FPPred.mem_P
  apply (fit.and (use.not.or same)).of_iff
  intro t
  exact logic _ _ _ _

def testSize (q : Polynomial ℕ) := Polynomial.C 2*q+Polynomial.C 2+Polynomial.X^3

theorem pair_iff (h : Drop.Contract q) (p x c : W) :
    (∀ v : W, v.length≤(testSize q).eval (pair (pair p x) c).length →
      pair (pair (pair p x) c) v∈judge) ↔ allows p x c := by
  simp only [judge,Set.mem_ofPred_eq,pairFst_pair,pairSnd_pair]
  constructor
  · intro all
    refine ⟨(all [] (Nat.zero_le _)).1,fun r size fail d small => ?_⟩
    have room : (pair r d).length≤(testSize q).eval (pair (pair p x) c).length := by
      have w : p.length≤(pair (pair p x) c).length := by rw [pair_length,pair_length];omega
      have rb : r.length≤q.eval (pair (pair p x) c).length :=
        size.trans_le ((h.bound p).trans (polynomial_eval_mono_nat q w))
      have db := small.trans (Nat.pow_le_pow_left w _)
      rw [pair_length,testSize,Polynomial.eval_add,Polynomial.eval_add,Polynomial.eval_mul,
        Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X]
      omega
    have hit := all _ room
    rw [pairFst_pair,pairSnd_pair] at hit
    exact hit.2 ⟨⟨size,fail⟩,small⟩
  exact fun a v _ => ⟨a.1,fun k => a.2 _ k.1.1 k.1.2 _ k.2⟩

theorem uniform (equal : Complexity.P=Complexity.NP) : ∃ F∈FP, gives F := by
  obtain ⟨q,h⟩ := Shore.contract
  obtain ⟨F,fp,ok⟩ := ReturnSearch.sigma_selector equal (Polynomial.X^3) (testSize q) poly
  refine ⟨F,fp,fun p x available => ?_⟩
  have inLang : pair p x∈polyExistsLang (Polynomial.X^3) (polyForallLang (testSize q) judge) := by
    obtain ⟨c,u⟩ := available
    refine ⟨c,?_,(pair_iff h _ _ _).mpr u⟩
    rw [Polynomial.eval_pow,Polynomial.eval_X]
    exact u.1.trans (Nat.pow_le_pow_left (show p.length≤(pair p x).length by rw [pair_length];omega) _)
  exact (pair_iff h p x _).mp (ok _ inLang).2

end
end KnotRoundTrip.Next.Saturation.Semantic
