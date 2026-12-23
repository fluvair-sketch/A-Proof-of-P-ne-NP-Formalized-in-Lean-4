import RealBoards

/-! The 0 and 1 can actually coexist on an unbounded family of ordinary
inputs, unconditionally. Only the observation level changes. The private
row number is never given to the decoder. -/
namespace BarrierRoundTrip.RealBoards
open Complexity
open FixedTests (packed)
open SecondExchange
open Weave.OddCube (Corner origin)
open scoped Classical
noncomputable section

private theorem reads (j : Slot 7) :
    ∃ f ∈ FP, ∀ x (a : SecondExchange.Board 7), f (wire x a) = a j := by
  cases j with
  | none =>
    exact ⟨_,mem_FP_comp pairSnd_mem_FP pairFst_mem_FP,fun _ _ => by
      simp [wire,pairSnd_pair,pairFst_pair]⟩
  | some i =>
    obtain ⟨f,h,ok⟩ := read_code_fp i
    exact ⟨_,mem_FP_comp (mem_FP_comp pairSnd_mem_FP pairSnd_mem_FP) h,fun _ _ => by
      simp [wire,pairSnd_pair,ok]⟩

theorem returns :
    ∃ (h : ℕ) (d : List ℕ → Weave.OddCube.Filling), 2 < h ∧
      ∀ n, readRows (root n) board h d = truthRow (root n) board := by
  choose get fp read using fun j : Corner => reads (e j)
  let L := fun j : Corner => {z | get j z = PanelFormula.candidate origin}
  have valid (j : Corner) : L j ∈ P :=
    FPPred.mem_P (BarrierRoundTrip.Board.eq_fp (fp j) (constFn_mem_FP _))
  choose k can using fun j => (FixedTests.test_iff _).mp (valid j)
  let h := Finset.univ.sup k
  choose d eq using fun j => (can j).mono (show k j ≤ h from Finset.le_sup (f:=k) (Finset.mem_univ j))
  let joint := fun z j => d j z
  have correct (n) : readRows (root n) board h joint = truthRow (root n) board := by
    funext i j
    change d j (PNP.TriangleSimulation.signature h (wire (packed (root n)) (board (e i)))) =
        decide (LivePairs.yes (cell (root n) board (e i) (e j)))
    rw [eq]
    apply decide_eq_decide.mpr
    change get j (wire (packed (root n)) (board (e i))) = PanelFormula.candidate origin ↔ _
    rw [read]
    unfold cell board
    rw [PanelFormula.injective.eq_iff,live]
  refine ⟨h,joint,Observations.must_rise (square 0) joint ?_,correct⟩
  rw [correct]
  exact (solved 0).2.2.1

theorem two_values :
    ∃ (h : ℕ) (d : List ℕ → Weave.OddCube.Filling), 2 < h ∧
      ∀ n, Square 2 (root n) board ∧ CheckedMenu.good fixed (root n) ∧
        (∀ c, total K15Code.f (readRows (root n) board 2 c) = 0) ∧
        total K15Code.f (readRows (root n) board h d) = 1 ∧
        ¬∃ D : List ℕ → List ℕ, ∀ i, obs h (packed (root n)) (board i) =
          D (obs 2 (packed (root n)) (board i)) := by
  obtain ⟨h,d,above,eq⟩ := returns
  refine ⟨h,d,above,fun n => ?_⟩
  have one : total K15Code.f (readRows (root n) board h d) = 1 := by
    rw [eq];exact (solved n).2.2.1
  exact ⟨square n,(solved n).1,(solved n).2.2.2,one,
    Observations.cannot_descend (square n) d one⟩
end
end BarrierRoundTrip.RealBoards

#print axioms BarrierRoundTrip.RealBoards.returns
#print axioms BarrierRoundTrip.RealBoards.two_values
