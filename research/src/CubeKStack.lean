import CubeKExtract
import CubeKCore

/-! Explicit inputs of the original ThreeBarriers stack. Its projected
table is identical at every address to the actual gate used above.
No arbitrary hidden truth table enters the statement. -/
namespace KnotRoundTrip.Next.Saturation.Drop
open Complexity BarrierRoundTrip ProjectedDensity Weave.OddCube
open scoped Classical
noncomputable section
set_option synthInstance.maxSize 2048
variable {q : Polynomial ℕ} {p c : W}

abbrev rules := KernelNormal.gate Shore.body
abbrev table (q : Polynomial ℕ) (p : W) := Stack.explicit Coast.power q rules p

theorem project_exact (q : Polynomial ℕ) (p : W)
    (a : Witness (Coast.power.eval p.length+1)) :
    project (table q p a)=folded q p (Stack.decode a) := by
  have mono : q.eval (pair p (Stack.decode a)).length ≤ Stack.width Coast.power q p :=
    polynomial_eval_mono_nat q (by rw [pair_length]; have := Stack.len a; omega)
  funext i j
  rw [project,folded,KernelNormal.mask]
  apply decide_eq_decide.mpr
  constructor
  · rintro ⟨w,hit⟩
    rw [table,Stack.explicit,decide_eq_true_eq] at hit
    exact ⟨_,hit⟩
  rintro ⟨v,bound,ok⟩
  obtain ⟨w,eq⟩ := Stack.covers v (bound.trans mono)
  exact ⟨w,by rw [table,Stack.explicit,decide_eq_true_eq,eq];exact ⟨bound,ok⟩⟩

theorem literal_lang (h : Contract q) :
    Shore.Q=UniformStack.lang K15Code.f Coast.power q rules := by
  change Shore.Q=KernelNormal.stack K15Code.f Coast.power q Shore.body
  rw [KernelNormal.stack_eq SecondExchange.odd_k15,←Coast.form h]
  exact Set.ext Shore.original

theorem explicit (h : Contract q) (p : W) :
    p∈Shore.Q ↔ Stack.accepts K15Code.f (table q p) := by
  rw [literal_lang h]
  exact (Stack.explicit_iff ..).symm

theorem real_level (h : Contract q) :
    UniformStack.publicRules rules ∧ ThreeBarriers.PublicForm Shore.Q ∧
    Shore.Q∈SigmaP 2 := by
  have ok : UniformStack.publicRules rules := KernelNormal.gate_P h.cheap
  have actual : ThreeBarriers.PublicForm Shore.Q :=
    ⟨Coast.power,q,rules,ok,explicit h⟩
  exact ⟨ok,actual,(ThreeBarriers.explicit_level _).mp actual⟩

theorem neg_slices (h : Contract q) (no : p∉Shore.Q)
    (a : Witness (Coast.power.eval p.length+1)) :
    project (table q p a)=normal true ∧
    LocalNatural.total K15Code.f (project (table q p a))=0xd93 := by
  have l : (Stack.decode a).length≤p.length^3 :=
    (Stack.len a).trans_eq (by simp only [Coast.power,Polynomial.eval_pow,Polynomial.eval_X])
  have g := (project_exact q p a).trans (on_bad h no l)
  exact ⟨g,by rw [g,ThreeBarriers.same_fold];exact words.2⟩

theorem positive_only (h : Contract q) (e : Complexity.P=Complexity.NP) :
    (Shore.Q∈Complexity.P) ∧
    ∃ F∈FP, ∀ p : W, p∈Shore.Q ↔
      (F p).length≤p.length^3 ∧ output (folded q p (F p))=1 := by
  obtain ⟨pub,g,_⟩ := real_level h
  obtain ⟨F,fp,k⟩ := UniformStack.returned e K15Code.f Coast.power q pub
  refine ⟨(ThreeBarriers.public_round_trip e _).mp g,F,fp,fun p => ⟨fun yes => ?_,?_⟩⟩
  · have m := k p ((literal_lang h) ▸ yes)
    rw [Coast.power,Polynomial.eval_pow,Polynomial.eval_X] at m
    exact m
  rintro ⟨small,one⟩
  have full := (ordinary h p _).mp one
  exact (Shore.original _).mpr ⟨full.1,_,small,full.2⟩

end
end KnotRoundTrip.Next.Saturation.Drop
