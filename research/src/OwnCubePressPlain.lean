import OwnCubePressEndpoint

/-! A direct family of exact 3-CNF control formulas with no Supply
assumption. Either the final bit is one, or the two E-bit words
must coincide. Use the same public Arity board and the same
fibre, suppress and pin definitions as the original branch. -/
namespace CoastlineQ.Own.Cube.OriginCut.Press
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open Coast.Native
open Quant
open scoped Classical
noncomputable section
open PNP.Replay (Square Slot Run Piece Bill)
open PNP.Weaving (Supply)
open PNP.PrefixLanguage (Live)
open Pairs (Input)
open IndexSAT
open Complexity.SAT BarrierRoundTrip

namespace Plain
variable {E : ℕ}

def upper (i : Fin E) : Clause :=
  [⟨false,i.val⟩,⟨true,E+i.val⟩,⟨true,E+E⟩]
def lower (i : Fin E) : Clause :=
  [⟨true,i.val⟩,⟨false,E+i.val⟩,⟨true,E+E⟩]
def example3 (E : ℕ) : CNF :=
  IndexSAT.room (E+E) :: (List.ofFn (upper (E:=E)) ++ List.ofFn (lower (E:=E)))

theorem legal (E : ℕ) : (example3 E).Is3CNF := by
  intro c mem
  rw [example3,List.mem_cons,List.mem_append] at mem
  rcases mem with rfl|h|h
  · rfl
  · obtain ⟨_,rfl⟩ := List.mem_ofFn.mp h;rfl
  obtain ⟨_,rfl⟩ := List.mem_ofFn.mp h;rfl

theorem gate (x y : Input E) (b : Bool) (tail : Bits) :
    Assignment.get (flags x y++(b::tail)) (E+E)=b := by
  have size : (flags x y).length=E+E := by simp [flags]
  rw [Assignment.get,List.getElem?_append_right size.le,←size,Nat.sub_self]
  rfl

theorem value (x y : Input E) (b : Bool) (tail : Bits) :
    CNF.eval (flags x y++(b::tail)) (example3 E)=true ↔ x=y ∨ b=true := by
  let w := flags x y++(b::tail)
  have a (i : Fin E) : Clause.eval w (upper i)=true ↔
      x i=false ∨ y i=true ∨ b=true := by
    simp only [upper,Clause.eval,List.any_cons,List.any_nil,Lit.eval,w,at_left,at_right,gate]
    cases x i <;> cases y i <;> cases b <;> decide
  have d (i : Fin E) : Clause.eval w (lower i)=true ↔
      x i=true ∨ y i=false ∨ b=true := by
    simp only [lower,Clause.eval,List.any_cons,List.any_nil,Lit.eval,w,at_left,at_right,gate]
    cases x i <;> cases y i <;> cases b <;> decide
  have taut : Clause.eval w (IndexSAT.room (E+E))=true := by
    simp only [IndexSAT.room,Clause.eval,List.any_cons,List.any_nil,Lit.eval,w,gate]
    cases b <;> rfl
  change CNF.eval w _=true ↔ _
  rw [example3,CNF.eval_cons,taut,Bool.true_and,CNF.eval,List.all_eq_true]
  constructor
  · intro pass
    by_cases openGate : b=true
    · exact .inr openGate
    left
    funext i
    have hi := (a i).mp (pass _ (List.mem_append_left _ (List.mem_ofFn.mpr ⟨i,rfl⟩)))
    have lo := (d i).mp (pass _ (List.mem_append_right _ (List.mem_ofFn.mpr ⟨i,rfl⟩)))
    cases e : x i <;> cases f : y i <;> simp_all
  intro ok c mem
  rcases List.mem_append.mp mem with h|h
  · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
    apply (a i).mpr
    rcases ok with rfl|on
    · cases x i <;> simp
    simp [on]
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
  apply (d i).mpr
  rcases ok with rfl|on
  · cases x i <;> simp
  simp [on]

def board (E : ℕ) := Scope.Arity.word (example3 E).encode

theorem real (x y : Input E) (b : Bool) :
    fibre (board E) (flags x y) b ↔ x=y ∨ b=true := by
  rw [board,fibre,verify_press]
  constructor
  · rintro ⟨w,⟨⟨φ,spelling,_,h⟩,_⟩,rest,eq⟩
    have same := CNF.encode_injective spelling
    subst φ;subst w
    rw [List.append_assoc,List.singleton_append] at h
    exact (value x y b rest).mp h
  intro ok
  have wide : E+E≤(example3 E).encode.length := by
    refine le_trans ?_ (CNF.maxVar_le_encode_length _)
    rw [example3,CNF.maxVar_cons]
    exact (le_max_left _ _).trans (le_max_left _ _)
  apply Switch.extendible (legal _) _ (List.prefix_refl _) ((value x y b []).mpr ok)
  simp [flags]
  omega

end Plain

end
end CoastlineQ.Own.Cube.OriginCut.Press
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Plain.legal
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Plain.value
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Plain.real
