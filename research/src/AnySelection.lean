import AnyWitness
import ReturnSearch

/-! Ask only for one arbitrary original witness on genuine, positive boards. The selector sees no test address, maximum, auxiliary label or initial formula. No requirement at all is imposed on off-promise inputs. -/
namespace KnotRoundTrip.Next.AnyTicket
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Shore
open scoped Classical
noncomputable section
variable {n m i j k : ℕ} {φ ψ : CNF} {a b u v : TotalAssignment} {x y z w : W}

open Scope.Arity (word permits)
variable {R : W → W}
def chooses (R : W → W) := ∀ x, x∈ThreeSAT.language → ThreeSAT.Witness x (R (word x))
def onFamily (R : W → W) :=
  ∀ x, x∈SAT.language → permits (start x) (R (start x))
def testPermits : Language := {z | permits (pairFst z) (pairSnd z)}
theorem quick : testPermits∈P := (Scope.Arity.permit_fp pairFst_mem_FP pairSnd_mem_FP).mem_P
theorem fast (eq : Complexity.P=NP) : ∃ R∈FP, chooses R := by
  obtain ⟨R,f,g⟩ := ReturnSearch.selector eq Polynomial.X quick
  refine ⟨R,f,fun x h => ?_⟩
  obtain ⟨w,v⟩ := (ThreeSAT.mem_language_iff_witness x).mp h
  have e := (Scope.Arity.tests _ _).mpr v
  have d : word x∈polyExistsLang Polynomial.X testPermits := by
    apply mem_polyExistsLang.mpr
    refine ⟨w,?_,?_⟩
    · have a := Scope.Arity.short_enough x
      have b := ThreeSAT.witness_length_le _ _ v
      rw [Polynomial.eval_X]
      unfold Shores.span at a
      omega
    simp only [testPermits,Set.mem_ofPred_eq,pairFst_pair,pairSnd_pair]
    exact e
  have g' := (g _ d).2
  simp only [testPermits,Set.mem_ofPred_eq,pairFst_pair,pairSnd_pair] at g'
  exact (Scope.Arity.tests _ _).mp g'
theorem restricted (q : chooses R) : onFamily R := by
  intro x s
  rw [authentic_yes s,Scope.Arity.tests]
  exact q _ ((solution x).mpr s)
theorem positive_iff (r : onFamily R) (x : W) :
    permits (start x) (R (start x)) ↔ x∈SAT.language :=
  ⟨fun u => (true_here _).mp ⟨_,u⟩,r x⟩
theorem collapse (f : R∈FP) (r : onFamily R) : Complexity.P=NP := by
  have g := Scope.Arity.permit_fp entry_fp (mem_FP_comp entry_fp f)
  exact SAT.NPHard_language.P_eq_NP_of_mem_P (g.of_iff (positive_iff r)).mem_P
theorem selectors : (∃ R∈FP, chooses R) ↔ Complexity.P=NP :=
  ⟨fun ⟨_,f,h⟩ => collapse f (restricted h),fast⟩
theorem every : (∃ R∈FP, onFamily R) ↔ Complexity.P=NP := by
  refine ⟨fun ⟨_,f,h⟩ => collapse f h,fun e => ?_⟩
  obtain ⟨R,f,t⟩ := fast e
  exact ⟨_,f,restricted t⟩
theorem universal :
    PNP.ArithmeticTransfer.SourceTransfer ↔
      ∀ R∈FP, ∃ x∈SAT.language, ¬ permits (start x) (R (start x)) := by
  rw [BarrierRoundTrip.Positive.Lap.r1_strength,ne_eq,←every]
  simp only [onFamily,not_exists,not_and,not_forall,exists_prop]

end
end KnotRoundTrip.Next.AnyTicket
