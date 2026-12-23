import CrossingMinimum

/-! Uniform optimization over answer words for a polynomial predicate. The result is genuinely minimum among all feasible words if any one fits the polynomial search radius. No cut point or witness is assumed computable a priori. -/
namespace KnotRoundTrip.Next.Crossing
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open CoastlineQ CoastlineQ.Own
open Coast.Native (Bits)
open scoped Classical
noncomputable section
variable {p c y r x z : Bits} {i j k a n t u : ℕ} {M : TM j} {T : ℕ → ℕ}

open BarrierRoundTrip
abbrev Relation := Bits → Bits → Prop
def Minimum (R : Relation) (v a : Bits) := R v a ∧ ∀ b, R v b → a.length≤b.length
def saves (R : Relation) : Language :=
  {z | (pairSnd z).length < (pairSnd (pairFst z)).length ∧
    R (pairFst (pairFst z)) (pairSnd z)}
variable {R : Relation}
theorem saving (cheap : pairLang R∈Complexity.P) : saves R∈Complexity.P := by
  have u : FPPred (fun z => z∈pairLang R) := exists_decisionFn_of_mem_P cheap
  have q := u.comp (mem_FP_pair (mem_FP_comp pairFst_mem_FP pairFst_mem_FP) pairSnd_mem_FP)
  have l := FPPred.le ((UnaryFn.length pairSnd_mem_FP).add (UnaryFn.const 1))
    (UnaryFn.length (mem_FP_comp pairFst_mem_FP pairSnd_mem_FP))
  apply FPPred.mem_P
  exact (l.and q).of_iff fun w => and_congr Iff.rfl (mem_pairLang_pair ..)

theorem cheap_minimum (e : Complexity.P=Complexity.NP) (q : pairLang R∈Complexity.P) :
    pairLang (Minimum R)∈Complexity.P := by
  have g : FPPred (fun z => z∈pairLang R) := exists_decisionFn_of_mem_P q
  have u : polyExistsLang Polynomial.X (saves R)∈Complexity.P :=
    e.symm ▸ exists_bound _ (saving q)
  have r : FPPred (fun z => z∈polyExistsLang Polynomial.X (saves R)) := exists_decisionFn_of_mem_P u
  apply FPPred.mem_P
  refine (g.and r.not).of_iff fun v => ?_
  simp only [pairLang,Minimum,Set.mem_ofPred_eq,mem_polyExistsLang,saves,
    pairFst_pair,pairSnd_pair,Polynomial.eval_X]
  constructor
  · rintro ⟨⟨x,y,rfl,g⟩,a⟩
    simp only [pairFst_pair,pairSnd_pair] at a
    refine ⟨x,y,rfl,g,fun z q => le_of_not_gt fun w => ?_⟩
    exact a ⟨z,by rw [pair_length];omega,w,q⟩
  rintro ⟨x,y,rfl,g,b⟩
  simp only [pairFst_pair,pairSnd_pair]
  refine ⟨⟨x,y,rfl,g⟩,?_⟩
  rintro ⟨c,_,l,f⟩
  exact Nat.not_le_of_lt l (b c f)
theorem optimize (e : Complexity.P=Complexity.NP) (h : pairLang R∈Complexity.P) (q : Polynomial ℕ) :
    ∃ J∈FP, ∀ p a, R p a → a.length≤q.eval p.length → Minimum R p (J p) := by
  obtain ⟨J,f,s⟩ := ReturnSearch.selector e q (cheap_minimum e h)
  refine ⟨J,f,fun p a u t => ?_⟩
  have g : ∃ n : ℕ, ∃ b, R p b ∧ b.length=n := ⟨_,_,u,rfl⟩
  obtain ⟨b,w,l⟩ := Nat.find_spec g
  have m : Minimum R p b := ⟨w,fun z h => l.trans_le (Nat.find_min' g ⟨z,h,rfl⟩)⟩
  have v : p∈polyExistsLang q (pairLang (Minimum R)) :=
    mem_polyExistsLang.mpr ⟨b,(m.2 a u).trans t,(mem_pairLang_pair ..).mpr m⟩
  exact (mem_pairLang_pair ..).mp (s p v).2

end
end KnotRoundTrip.Next.Crossing
