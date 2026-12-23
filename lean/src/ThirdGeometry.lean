import ThirdClock
import ThirdWideLive

/-! No oracle or additional compression. The widened rival meets
the full original geometry, including all column views and all rows. -/
namespace Elevator.Third.Wide
open Complexity Complexity.SAT BarrierRoundTrip FixedTests SecondExchange
open Weave.OddCube (Corner origin add)
open PNP.TriangleSimulation
open scoped Classical
noncomputable section

theorem columns (u a : Bits) (l : a.length=22) (p q : Corner) :
    signature 2 (pair u (PanelFormula.candidate p++a)) =
    signature 2 (pair u (PanelFormula.candidate q++a)) := by
  apply PairedCone.same
  refine ⟨by rw [List.length_append,List.length_append,
    PanelFormula.length_candidate,PanelFormula.length_candidate],
    by rw [List.length_append,PanelFormula.length_candidate,l],?_⟩
  intro k odd
  by_cases b : k<8
  · rw [List.getElem?_append_left (b.trans_eq (PanelFormula.length_candidate p).symm),
      List.getElem?_append_left (b.trans_eq (PanelFormula.length_candidate q).symm)]
    exact Static.first.2.2 _ _ _ odd
  · rw [List.getElem?_append_right ((PanelFormula.length_candidate _).trans_le (le_of_not_gt b)),
       List.getElem?_append_right ((PanelFormula.length_candidate _).trans_le (le_of_not_gt b)),
       PanelFormula.length_candidate,PanelFormula.length_candidate]

theorem geometry (f : CNF) (a : Bits) (l : a.length=22) :
    Board.geometry 2 (Static.base (word f 5)) (Static.main a) := by
  have old := Static.geometry Static.first (Screen.source true f) a (by rw [l])
  refine ⟨fun i => ?_,geometry_rows f a l,old.2.2.1,fun i j t => ?_⟩
  · refine ⟨8+a.length,?_,fun j => ⟨List.nil_prefix,Static.row_length Static.first _ _ _⟩⟩
    change 8+a.length≤(pairFst (word f 5)).length+1
    rw [word,pairFst_pair,l,form,CNF.encode_append,List.length_append]
    have lb : 378≤(Tail.π0 f).encode.length := by
      rw [Tail.π0,Pinned.exact3,Screen.strip,CNF.encode_append,List.length_append,front_length]
      omega
    omega
  · exact columns (pairFst (word f 5)) a l (add (e.symm i) (e.symm t)) (add (e.symm j) (e.symm t))

theorem positive (f : CNF) : allAddresses (word f 5) ∧ word f 5∈Circuit.closed :=
  live22 f (geometry f)

theorem illegal (f : CNF) {h : ℕ} (lo : 0<h) (hi : h≤4) :
    ¬anyAddress (word f h) := by
  rintro ⟨a,v⟩
  have l : a.length=2+4*h :=
    (Stars.address_length (show Stars.vertex _ _ from v.1)).symm.trans (width f h)
  exact excluded f lo hi a l v.2.1.2.1

end
end Elevator.Third.Wide
#print axioms Elevator.Third.Wide.positive
#print axioms Elevator.Third.Wide.illegal
