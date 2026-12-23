import PinnedCheck

/-! The user may keep not just one row flag, but the entire collection
of level-two reports, the exact root, and all diagonal prefixes. These
data still do not determine the value of a nominated panel. The first
separation of the two particular panels is at level three. -/
namespace BarrierRoundTrip.Pinned
open Complexity Complexity.SAT LivePairs FixedTests SecondExchange
open Weave.OddCube (Corner origin add)
open PanelFormula (candidate)
open scoped Classical
noncomputable section

abbrev I := Slot 7
abbrev Record := Query × (I → W) × (I → List ℕ) × (I → I → List ℕ)
def observe (k : ℕ) (q : Query) (A : Panel 7) : Record :=
  (q,fun i => A i i,fun i => obs k (packed q) (A i),fun i j => view k (cell q A i j))

theorem same_record (φ : CNF) :
    observe 2 (root φ) mainPanel = observe 2 (root φ) alternative := by
  refine Prod.ext rfl ?_
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext i
    change candidate (add (e.symm i) (e.symm i)) =
      alternate (add (e.symm i) (e.symm i))
    rw [(by decide : ∀ a : Corner, add a a = origin) (e.symm i)]
    rfl
  · funext i
    change obs 2 (packed (root φ)) (mainPanel i) = obs 2 (packed (root φ)) (alternative i)
    have first := power φ PanelFormula.length_candidate i
    have other := power φ (c:=alternate) (fun _ => rfl) i
    unfold obs wire
    exact PowerCone.paired _ _ _ (Nat.add_right_cancel (first.trans other.symm)) _ first
  · funext i j
    change view 2 (cell (root φ) mainPanel i j) = view 2 (cell (root φ) alternative i j)
    apply PairedCone.same
    refine ⟨rfl,show 8 % 2 = 0 by decide,?_⟩
    intro u odd
    change (mainPanel i j)[u]? = (alternative i j)[u]?
    by_cases short : u < 8
    · rcases (show u=1 ∨ u=3 ∨ u=5 ∨ u=7 by omega) with rfl|rfl|rfl|rfl <;> rfl
    · rw [List.getElem?_eq_none (show (mainPanel i j).length ≤ u from Nat.le_of_not_lt short),
          List.getElem?_eq_none (show (alternative i j).length ≤ u from Nat.le_of_not_lt short)]

theorem distinguish (φ : CNF) (k : ℕ) :
    observe k (root φ) mainPanel = observe k (root φ) alternative ↔ k ≤ 2 := by
  constructor
  · intro eq
    by_contra! high
    have native := congrArg (fun p : Record => p.2.2.2 (e origin) (e switch)) eq
    change view k (cell (root φ) mainPanel (e origin) (e switch)) =
      view k (cell (root φ) alternative (e origin) (e switch)) at native
    have low := LivePairs.lower (show 3 ≤ k by omega) native
    simp only [cell,mainPanel,alternative,make,Equiv.symm_apply_apply] at low
    let u := delimit (root φ).1 ++ [true,false,true,false,false,false]
    let v := delimit (root φ).1 ++ [true,false,true,false,true,false]
    have bad := ReadEnd.signature_ends_ne v u
    apply bad
    rw [show v ++ [true,false] =
          pair (root φ).1 (alternate (add origin switch)) by
            unfold v; rw [List.append_assoc];rfl,
        show u ++ [false,false] =
          pair (root φ).1 (candidate (add origin switch)) by
            unfold u; rw [List.append_assoc];rfl]
    exact low.symm
  · intro le
    obtain ⟨drop,h⟩ := PNP.TriangleSimulation.signature_refines le
    let changeLevel : Record → Record := fun r =>
      (r.1,r.2.1,fun i => drop (r.2.2.1 i),fun i j => drop (r.2.2.2 i j))
    have changeAt (A : Panel 7) :
        changeLevel (observe 2 (root φ) A) = observe k (root φ) A :=
      Prod.ext rfl (Prod.ext rfl (Prod.ext (funext fun _ => h _)
        (funext fun _ => funext fun _ => h _)))
    exact (changeAt _).symm.trans ((congrArg changeLevel (same_record φ)).trans (changeAt _))

/-- The decoder could be arbitrary, even uncomputable. The key
restriction is precisely the information in the supplied record. -/
theorem loss (φ : CNF) (three : φ.Is3CNF) (sat : φ.Satisfiable) :
    ¬∃ d : Record → BitVec 12, ∀ A : Panel 7,
      Board.geometry 2 (root φ) A → Board.diagonal (root φ) A (fun _ => easy) →
        d (observe 2 (root φ) A) = total K15Code.f (truthRow (root φ) A) := by
  rintro ⟨d,works⟩
  have diag : Board.diagonal (root φ) alternative (fun _ => easy) := by
    intro i
    refine ⟨constant_ok φ three,?_⟩
    change alternate (add (e.symm i) (e.symm i)) <+: easy
    rw [(by decide : ∀ a : Corner, add a a = origin) (e.symm i)]
    exact List.prefix_rfl
  have a := works mainPanel (main_geom φ) (positive φ three)
  have b := works alternative (alt_geom φ) diag
  rw [same_record,b,(spatial _ _ _ (alt_square φ three)).1,
    reading φ three,ite_eq_left sat] at a
  contradiction

end
end BarrierRoundTrip.Pinned

#print axioms BarrierRoundTrip.Pinned.same_record
#print axioms BarrierRoundTrip.Pinned.distinguish
#print axioms BarrierRoundTrip.Pinned.loss
