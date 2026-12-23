import StaticLanguage

/-! The exact diagonal relation has the same upper level as the scalar
problem. It need not be equivalent to the scalar on arbitrary inputs. -/
namespace BarrierRoundTrip.Static
open Complexity LivePairs FixedTests SecondExchange
open scoped Classical
noncomputable section

def check : Language := {t |
  let y := pairFst (pairFst t)
  let a := pairSnd (pairFst t)
  valid y a ∧ Board.off (base y) (main a) (pairSnd t)}

theorem check_pair (y a w : W) : pair (pair y a) w ∈ check ↔
    valid y a ∧ Board.off (base y) (main a) w := by
  simp only [check,Set.mem_ofPred_eq,pairFst_pair,pairSnd_pair]

theorem check_P : check ∈ P := by
  have y := mem_FP_comp pairFst_mem_FP pairFst_mem_FP
  have a := mem_FP_comp pairFst_mem_FP pairSnd_mem_FP
  have f := mem_FP_comp y pairFst_mem_FP
  have off : FPPred (fun t => Board.off (base (pairFst (pairFst t)))
      (main (pairSnd (pairFst t))) (pairSnd t)) := by
    unfold Board.off
    exact Context.finite_all fun i => Context.finite_all fun j =>
      (FPPred.const (j=i)).or (Board.ext_fp f (entry_fp a i j) pairSnd_mem_FP).not
  exact FPPred.mem_P ((valid_fp y a).and off)

theorem named_eq :
    named = polyExistsLang Polynomial.X (polyForallLang (Polynomial.X+1) check) := by
  ext y
  simp only [named,Set.mem_ofPred_eq,mem_polyExistsLang,mem_polyForallLang,check_pair,
    Polynomial.eval_add,Polynomial.eval_one,Polynomial.eval_X]
  constructor
  · rintro ⟨a,ok,sq⟩
    exact ⟨a,bound ok,fun w _ => ⟨ok,fun i j =>
      or_iff_not_imp_left.mpr fun ne h => ne (((sq.1 i).2 j).mp ⟨_,h⟩)⟩⟩
  · rintro ⟨a,_,all⟩
    have ok := (all [] (Nat.zero_le _)).1
    have g := ok.2.1
    refine ⟨a,ok,⟨fun i => ⟨g.1 i,fun j => ⟨?_,?_⟩⟩,g.2⟩⟩
    · rintro ⟨w,h⟩
      have le : w.length ≤ (pairFst y).length+1 := SAT.ThreeSAT.witness_length_le _ _ h.1
      have cap := pairFst_length_le y
      exact ((all w (by rw [pair_length];omega)).2 i j).resolve_right (not_not.mpr h)
    · intro eq
      subst j
      exact ⟨_,ok.2.2 i⟩

theorem named_upper : named ∈ SigmaP 2 := by
  rw [named_eq]
  exact sigma_two _ _ check_P

theorem released_np : released ∈ NP := by
  let feed := fun z => if valid (pairFst z) (pairSnd z) then packed (base (pairFst z)) else []
  have fp : feed ∈ FP := (valid_fp pairFst_mem_FP pairSnd_mem_FP).ite_mem_FP
    (mem_FP_pair (mem_FP_comp pairFst_mem_FP pairFst_mem_FP) (constFn_mem_FP []))
    (constFn_mem_FP [])
  have empty : [] ∉ Board.language 2 := by
    intro hit
    have size := congrArg List.length hit.1
    rw [packed,pair_length,List.length_nil] at size
    omega
  have atPair (y a : W) : feed (pair y a) ∈ Board.language 2 ↔
      valid y a ∧ packed (base y) ∈ Board.language 2 := by
    simp only [feed,pairFst_pair,pairSnd_pair]
    by_cases ok : valid y a <;> simp [ok,empty]
  rw [← CoLevel.projection]
  refine ⟨Polynomial.X,_,mem_NP_preimage fp (AllLevels.mem_np 2),?_⟩
  ext y
  simp only [released,Set.mem_ofPred_eq,Set.mem_preimage,mem_polyExistsLang,Polynomial.eval_X,atPair]
  exact ⟨fun ⟨a,ok,h⟩ => ⟨a,bound ok,ok,h⟩,fun ⟨a,_,ok,h⟩ => ⟨a,ok,h⟩⟩

end
end BarrierRoundTrip.Static
#print axioms BarrierRoundTrip.Static.named_upper
#print axioms BarrierRoundTrip.Static.released_np
