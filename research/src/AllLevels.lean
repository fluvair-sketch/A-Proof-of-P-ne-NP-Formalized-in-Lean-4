import ContextMax
import LayerCoverage

/-! The existential/universal definition of the original board language
can be reduced to a *single* existential block, for every fixed k. The
verification procedure below checks a found/not-found pattern, not
universal unsatisfiability of the very panel submitted. -/
namespace BarrierRoundTrip.AllLevels
open Complexity LivePairs FixedTests
open SecondExchange (Square cell)
open Context (Grid checkGrid found)
open scoped Classical
noncomputable section

abbrev W := List Bool

def accepts (k l : ℕ) (x z : W) :=
  packed (Board.root x) = x ∧ Board.geometry k (Board.root x) (Board.grid z) ∧
  checkGrid l (Board.root x) (Board.grid z)

def verifier (k l : ℕ) : Language := {t | accepts k l (pairFst t) (pairSnd t)}

theorem verifier_pair (k l : ℕ) (x z : W) :
    pair x z ∈ verifier k l ↔ accepts k l x z := by
  simp only [verifier,Set.mem_ofPred_eq,pairFst_pair,pairSnd_pair]

theorem verifier_P (k l : ℕ) : verifier k l ∈ P := by
  have x := mem_FP_comp pairFst_mem_FP pairFst_mem_FP
  have p := mem_FP_comp pairFst_mem_FP pairSnd_mem_FP
  have hpq := mem_FP_pair x p
  have canon := Board.eq_fp hpq pairFst_mem_FP
  have entry (i j : Context.I) : (fun t => Board.grid (pairSnd t) i j) ∈ FP :=
    mem_FP_comp pairSnd_mem_FP (Board.get_fp (.inl (i,j)))
  have geom := Board.geometry_fp k x p (fun t => Board.grid (pairSnd t)) entry
  have flags (i j : Context.I) : FPPred (fun t =>
      found l (packed (Board.root (pairFst t))) (cell (Board.root (pairFst t))
        (Board.grid (pairSnd t)) i j) ↔ j=i) := by
    have read := Context.found_fp l hpq x (entry i j)
    by_cases eq : j=i
    · exact read.of_iff fun _ => by simp only [eq,iff_true,cell,packed,Board.root,Function.comp_apply]
    · exact read.not.of_iff fun _ => by simp only [eq,iff_false,cell,packed,Board.root,Function.comp_apply]
  have test : FPPred (fun t => checkGrid l (Board.root (pairFst t))
      (Board.grid (pairSnd t))) := by
    unfold checkGrid
    exact Context.finite_all fun i => Context.finite_all (flags i)
  exact FPPred.mem_P (canon.and (geom.and test))

theorem one {k l : ℕ} (back : Context.recovers k l) :
    Board.language k = polyExistsLang Board.outer (verifier k l) := by
  ext x
  constructor
  · rintro ⟨canon,A,sq⟩
    have hit : Context.below k (Board.root x) (Board.root x).2 :=
      ⟨A,sq,Context.base_pre sq⟩
    obtain ⟨B,real,_,last⟩ := Context.terminal hit
    have pos (i : Board.I) : ∃ w, Follow.Ext (cell (Board.root x) B i i) w :=
      ((real.1 i).2 i).mpr rfl
    choose w live using pos
    refine ⟨Board.encode B w,Board.length_bound real live,(verifier_pair _ _ _ _).mpr ?_⟩
    rw [accepts,(Board.decoded B w).1]
    exact ⟨canon,⟨fun i => (real.1 i).1,real.2⟩,Context.correct_last back real last⟩
  · rintro ⟨z,_,mem⟩
    obtain ⟨canon,geom,test⟩ := (verifier_pair _ _ _ _).mp mem
    refine ⟨canon,?_⟩
    rcases Context.repair back geom test with sq|⟨_,_,_,_,A,sq,_⟩
    · exact ⟨_,sq⟩
    · exact ⟨A,sq⟩

/-- No class equality or lower bound assumption occurs here. The larger
level l depends on the fixed k, not on x, z, or any private row. -/
theorem erase (k : ℕ) :
    ∃ l ≥ k, polyExistsLang Board.outer (polyForallLang Board.inner (Board.check k)) =
      polyExistsLang Board.outer (verifier k l) ∧ verifier k l ∈ P := by
  obtain ⟨l,ge,back⟩ := Context.amplify k
  exact ⟨l,ge,(Board.stack k).symm.trans (one back),verifier_P k l⟩

theorem mem_np (k : ℕ) : Board.language k ∈ NP := by
  obtain ⟨l,_,back⟩ := Context.amplify k
  rw [one back]
  exact exists_bound _ (verifier_P _ _)

theorem complete_iff (k : ℕ) :
    NPComplete (Board.language k) ↔ (Board.language k).Nonempty :=
  ⟨fun h => (Coverage.hard_iff k).mp h.2,
    fun h => ⟨mem_np k,(Coverage.hard_iff k).mpr h⟩⟩

theorem classification (k : ℕ) :
    Board.language k = ∅ ∨ NPComplete (Board.language k) := by
  rw [complete_iff]
  exact Set.eq_empty_or_nonempty _

theorem unbounded : (∀ k, NPComplete (Board.language k)) ↔ P ≠ NP := by
  simp_rw [complete_iff]
  exact Board.survival

theorem second_hard_iff (k : ℕ) :
    (∀ T ∈ SigmaP 2, T ≤ₚ Board.language k) ↔
      (Board.language k).Nonempty ∧ NP = coNP := by
  constructor
  · intro hard
    have low := SigmaP_subset_SigmaP_succ 1
    rw [sigma_one] at low
    refine ⟨Coverage.hard_nonempty (fun T ht => hard T (low ht)),CoLevel.sigma_two_iff.mp
      (Set.Subset.antisymm ?_ low)⟩
    intro T h
    obtain ⟨f,fp,e⟩ := hard T h
    rw [show T = f ⁻¹' Board.language k from Set.ext e]
    exact mem_NP_preimage fp (mem_np k)
  · rintro ⟨hit,eq⟩
    rw [CoLevel.sigma_two_iff.mpr eq]
    exact Coverage.hard_of_hit hit
end
end BarrierRoundTrip.AllLevels

#print axioms BarrierRoundTrip.AllLevels.verifier_P
#print axioms BarrierRoundTrip.AllLevels.erase
#print axioms BarrierRoundTrip.AllLevels.mem_np
#print axioms BarrierRoundTrip.AllLevels.classification
#print axioms BarrierRoundTrip.AllLevels.unbounded
#print axioms BarrierRoundTrip.AllLevels.second_hard_iff
