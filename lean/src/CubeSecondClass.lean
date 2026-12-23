import CubePunctureClass

/-! A polynomially verifiable distinction between at least two actual
failure classes. Two reported strings alone do not suffice. A third
string is a short original candidate separating their two tests. -/
namespace KnotRoundTrip.Next.Saturation.Mask
open Complexity BarrierRoundTrip Feedback.Native
open PNPBlueprint.FixedAlternation.NativeSafety
open scoped Classical
noncomputable section
variable {p c r s d : W} {q : Polynomial ℕ}

def splitLanguage : Language := {z | split (pairFst z) (pairSnd z)}

def witness (p c r s d : W) :=
  c.length≤p.length^3 ∧ r.length=Shore.width p ∧ s.length=Shore.width p ∧
    d.length≤p.length^3 ∧ ¬demand p c r ∧ ¬demand p c s ∧ ¬demand p d r ∧ demand p d s

def reason : Language := {x | witness (pairFst (pairFst x)) (pairSnd (pairFst x))
  (pairFst (pairFst (pairSnd x))) (pairSnd (pairFst (pairSnd x))) (pairSnd (pairSnd x))}

theorem split_iff_exists (p c : W) :
    split p c ↔ c.length≤p.length^3 ∧
      ∃ r s, r.length=Shore.width p ∧ s.length=Shore.width p ∧
        ¬demand p c r ∧ ¬demand p c s ∧ ¬Semantic.same p r s := by
  constructor
  · rintro ⟨l,r,s,d,a,b,k,u,v,n,m⟩
    exact ⟨l,r,s,a,b,u,v,fun eq => n ((eq d k).mpr m)⟩
  rintro ⟨l,r,s,a,b,u,v,e⟩
  unfold Semantic.same at e
  push Not at e
  obtain ⟨d,k,diff⟩ := e
  rcases diff with ⟨h,n⟩|⟨n,h⟩
  · exact ⟨l,s,r,d,b,a,k,v,u,n,h⟩
  exact ⟨l,r,s,d,a,b,k,u,v,n,h⟩

theorem evaluate_fp {f c r : W → W} (u : f∈FP) (v : c∈FP) (w : r∈FP) :
    FPPred (fun z => demand (f z) (c z) (r z)) := by
  obtain ⟨_,h⟩ := Shore.contract
  have ok : FPPred (fun z => z∈Shore.body) := exists_decisionFn_of_mem_P h.cheap
  exact ok.comp (mem_FP_pair (mem_FP_pair u v) w)

theorem reason_poly : reason∈Complexity.P := by
  have p := mem_FP_comp pairFst_mem_FP pairFst_mem_FP
  have c := mem_FP_comp pairFst_mem_FP pairSnd_mem_FP
  have above := mem_FP_comp pairSnd_mem_FP pairFst_mem_FP
  have r := mem_FP_comp above pairFst_mem_FP
  have s := mem_FP_comp above pairSnd_mem_FP
  have d := mem_FP_comp pairSnd_mem_FP pairSnd_mem_FP
  have w := (uniformCompactRowLength_unary 2).comp p
  have cap := (UnaryFn.length p).pow_const 3
  have two := (evaluate_fp p d r).not.and (evaluate_fp p d s)
  have hit := (evaluate_fp p c r).not.and ((evaluate_fp p c s).not.and two)
  exact ((FPPred.le (UnaryFn.length c) cap).and ((FPPred.eq (UnaryFn.length r) w).and
    ((FPPred.eq (UnaryFn.length s) w).and ((FPPred.le (UnaryFn.length d) cap).and hit)))).mem_P

def ceiling (q : Polynomial ℕ) :=
  Polynomial.C 6*q+Polynomial.C 6+Polynomial.X^3

theorem expanded (h : Drop.Contract q) : splitLanguage=polyExistsLang (ceiling q) reason := by
  ext x
  rw [mem_polyExistsLang]
  simp only [splitLanguage,Set.mem_ofPred_eq,reason,pairFst_pair,pairSnd_pair]
  constructor
  · rintro ⟨l,r,s,d,a,b,k,u,v,i,j⟩
    refine ⟨pair (pair r s) d,?_,?_⟩
    · have w : Shore.width (pairFst x)≤q.eval x.length :=
        (h.bound _).trans (polynomial_eval_mono_nat q (pairFst_length_le x))
      have v := k.trans (Nat.pow_le_pow_left (pairFst_length_le x) _)
      rw [pair_length,pair_length,ceiling,Polynomial.eval_add,Polynomial.eval_add,
        Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X]
      omega
    simp only [pairFst_pair,pairSnd_pair]
    exact ⟨l,a,b,k,u,v,i,j⟩
  rintro ⟨y,_,v⟩
  exact ⟨v.1,_,_,_,v.2⟩

theorem poly : splitLanguage∈Complexity.NP := by
  obtain ⟨q,h⟩ := Shore.contract
  rw [expanded h]
  exact exists_bound _ reason_poly

end
end KnotRoundTrip.Next.Saturation.Mask
