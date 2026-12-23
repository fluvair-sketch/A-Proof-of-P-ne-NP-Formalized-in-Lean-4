import SigmaPanels
import Demo

/-! What comes back down when P=NP is assumed? A correct decider for
each level, and a single cutoff past which no square exists at all. -/
namespace BarrierRoundTrip.Board
open Complexity LivePairs FixedTests CheckedMenu
open SecondExchange (Square cell)
open scoped Classical

theorem collapse_of_solver {f : Program} (sol : solves f) : P = NP := by
  have reduce : SAT.ThreeSAT.language ≤ₚ domain f := by
    refine ⟨fun x => pair x [], mem_FP_pair id_mem_FP (constFn_mem_FP []), fun x => ?_⟩
    rw [SAT.ThreeSAT.mem_language_iff_witness]
    constructor
    · rintro ⟨w,hw⟩
      exact (agrees f (x,[])).mpr (sol _ ⟨w,hw,List.nil_prefix⟩)
    · intro h
      exact ⟨_,((agrees f (x,[])).mp h).1⟩
  exact SAT.ThreeSAT.NPHard_language.P_eq_NP_of_mem_P (reduce.mem_P (poly f))

theorem cutoff (equal : P = NP) : ∃ K, ∀ k ≥ K, language k = ∅ := by
  obtain ⟨s⟩ := PNP.ArithmeticTransfer.supply_of_collapse equal
  refine ⟨s.reader.level, fun k ge => Set.eq_empty_of_forall_notMem ?_⟩
  rintro x ⟨_,B,sq⟩
  let i : I := none
  let j : I := some 0
  let a := cell (root x) B i i
  let b := cell (root x) B j i
  have y : yes a := ((sq.1 i).2 i).mpr rfl
  have n : ¬yes b := mt ((sq.1 j).2 i).mp (by decide)
  have same : view s.reader.level a = view s.reader.level b := lower ge (sq.2.2.2 i j i)
  have answer : s.reader.answers a.1 a.2 = s.reader.answers b.1 b.2 :=
    congrArg s.reader.decode same
  exact n ((s.correct b.1 b.2).mp (answer.symm.trans ((s.correct a.1 a.2).mpr y)))

theorem missing_level {k : ℕ} (empty : language k = ∅) : P = NP := by
  obtain ⟨f,build⟩ := SecondExchange.finite_square (m:=7) (by decide) k
  apply collapse_of_solver (f:=f)
  intro q live
  by_contra bad
  have e := (packed_iff k q).mpr (build q live bad)
  rw [empty] at e
  exact e

theorem survival : (∀ k, (language k).Nonempty) ↔ P ≠ NP := by
  constructor
  · intro all equal
    obtain ⟨k,stop⟩ := cutoff equal
    exact (all k).ne_empty (stop k le_rfl)
  · intro ne k
    exact Set.nonempty_iff_ne_empty.mpr (mt missing_level ne)

theorem round_trip (equal : P = NP) :
    (∀ k, language k ∈ P) ∧ (∃ K, ∀ k ≥ K, language k = ∅) ∧
    (language 1).Nonempty :=
  ⟨decidable_after_return equal, cutoff equal,
   packed SecondExchange.Demo.q, (packed_iff _ _).mpr ⟨_,SecondExchange.Demo.square⟩⟩

end BarrierRoundTrip.Board

#print axioms BarrierRoundTrip.Board.round_trip
#print axioms BarrierRoundTrip.Board.survival
