import PairedCone
import ReadEnd
import PNP.PrefixLanguage

/-! One exact three-literal CNF. The candidate prefixes have free
positions 0, 2 and 6 and agree on every odd zero-based position. -/
namespace BarrierRoundTrip.PanelFormula
open Complexity Complexity.SAT PNP.TriangleSimulation

def formula : CNF :=
  [[⟨true,0⟩,⟨true,0⟩,⟨true,0⟩],
   [⟨true,2⟩,⟨true,2⟩,⟨true,2⟩],
   [⟨true,6⟩,⟨true,6⟩,⟨true,6⟩]]

def q := (formula.encode, ([] : List Bool))

def candidate (x : Bool × Bool × Bool) :=
  [!x.1,false,!x.2.1,false,false,false,!x.2.2,false]

theorem length_formula : formula.encode.length = 90 := rfl
theorem length_candidate (x) : (candidate x).length = 8 := rfl

theorem injective : Function.Injective candidate := by
  intro x y
  exact (by decide : ∀ a b, candidate a = candidate b → a = b) x y

theorem accepted : ThreeSAT.Witness formula.encode (candidate (false,false,false)) :=
  ⟨⟨formula,rfl,by rw [length_candidate,length_formula]; decide,rfl⟩,
   (ThreeSAT.Syntax.encode_mem_language_iff formula).mpr (by decide)⟩

theorem eval_forced (x : Bool × Bool × Bool) (t : List Bool)
    (h : CNF.eval (candidate x ++ t) formula = true) : x = (false,false,false) := by
  rcases x with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> first | rfl | exact (Bool.false_ne_true h).elim

theorem exactly (x) : PNP.PrefixLanguage.Live formula.encode (candidate x) ↔
    x = (false,false,false) := by
  constructor
  · rintro ⟨w,⟨⟨g,hg,_,sat⟩,_⟩,tail,rfl⟩
    have eq : formula = g := CNF.encode_injective hg
    subst g
    exact eval_forced x tail sat
  · rintro rfl
    exact ⟨_,accepted,List.prefix_rfl⟩

theorem match2_any (z : List Bool) (x y : Bool × Bool × Bool) :
    signature 2 (pair z (candidate x)) = signature 2 (pair z (candidate y)) := by
  apply PairedCone.same
  refine ⟨rfl,by rw [length_candidate],?_⟩
  intro j odd
  by_cases short : j < 8
  · rcases (show j=1 ∨ j=3 ∨ j=5 ∨ j=7 by omega) with rfl|rfl|rfl|rfl <;> rfl
  · rw [List.getElem?_eq_none ((length_candidate x).trans_le (Nat.le_of_not_gt short)),
        List.getElem?_eq_none ((length_candidate y).trans_le (Nat.le_of_not_gt short))]

theorem split3_any (z : List Bool) :
    signature 3 (pair z (candidate (false,false,false))) ≠
    signature 3 (pair z (candidate (false,false,true))) := by
  have ending (b : Bool) : pair z (candidate (false,false,b)) =
      (delimit z ++ [true,false,true,false,false,false]) ++ [!b,false] := by
    rw [List.append_assoc]
    rfl
  rw [ending false,ending true]
  exact ReadEnd.signature_ends_ne _ _

theorem match2 (x y) :
    signature 2 (pair formula.encode (candidate x)) =
    signature 2 (pair formula.encode (candidate y)) :=
  match2_any formula.encode x y

theorem split3 :
    signature 3 (pair formula.encode (candidate (false,false,false))) ≠
    signature 3 (pair formula.encode (candidate (false,false,true))) :=
  split3_any formula.encode

end BarrierRoundTrip.PanelFormula

#print axioms BarrierRoundTrip.PanelFormula.length_formula
#print axioms BarrierRoundTrip.PanelFormula.length_candidate
#print axioms BarrierRoundTrip.PanelFormula.injective
#print axioms BarrierRoundTrip.PanelFormula.exactly
#print axioms BarrierRoundTrip.PanelFormula.accepted
#print axioms BarrierRoundTrip.PanelFormula.eval_forced
#print axioms BarrierRoundTrip.PanelFormula.match2_any
#print axioms BarrierRoundTrip.PanelFormula.split3_any
#print axioms BarrierRoundTrip.PanelFormula.match2
#print axioms BarrierRoundTrip.PanelFormula.split3
