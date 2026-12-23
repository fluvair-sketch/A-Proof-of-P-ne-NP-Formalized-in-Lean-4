import OwnCubePressRepeated

/-! An unconditional FP first stage for the shared-prefix game.
Reuse the original Fourth.middle. The reverse printer reads that
board alone, adds a tautological clause at index 5, and exposes
four public six-bit prefixes of equal length. The common one is
equivalent to setting exactly the four original controls high. -/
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

namespace Shared.Four
open Shore hiding Bits
variable {z : Bits}

def output (dir : Bool) (v : Bits) := (expand dir false 5 v).encode
def label (a b : Bool) : Bits := [true,true,true,b,a,false]

theorem label_size (a b : Bool) : (label a b).length=6 := rfl

theorem printed (dir : Bool) :
    output dir∈FP ∧ (fun z => output dir (Fourth.middle z))∈FP :=
  by
    have fp : output dir∈FP := fixed_printer dir false 5
    have act := mem_FP_comp Fourth.first_fp fp
    exact ⟨fp,act⟩

theorem same (dir : Bool) (z w : Bits) :
    CNF.eval w (expand dir false 5 (Fourth.middle z))=true ↔
      Fourth.ok (Tandem.middle z) (Assignment.get w) := by
  rw [expand,condition,and_iff_left (by simp),←CNF.evalTotal_get_internal,Fourth.reads z dir,
    Fourth.actual]

theorem pinned (a b : Bool) (w : Bits) (prefixWord : label a b <+: w) :
    (Fourth.key (Assignment.get w) ↔ a=false) ∧
    (Fourth.high (Assignment.get w) ↔ b=true) := by
  obtain ⟨tail,rfl⟩ := prefixWord
  simp [Fourth.key,Fourth.high,label,Assignment.get]

theorem allowed (dir : Bool) (z : Bits) (a b : Bool) :
    Live (output dir (Fourth.middle z)) (label a b) ↔
      a=false ∧ (b=false ∨ z∈SAT.language) := by
  let φ := expand dir false 5 (Fourth.middle z)
  have size : (label a b).length≤φ.encode.length+1 :=
    Nat.succ_le_succ (enough dir false 5 _)
  have good : φ.Is3CNF := syntax3 _ _ (Scope.type_reverse dir _)
  constructor
  · rintro ⟨w,⟨⟨ψ,c,_,ok⟩,_⟩,pre⟩
    have id : φ=ψ := CNF.encode_injective c
    subst ψ
    have test := (same dir z w).mp ok
    have cut := pinned a b w pre
    refine ⟨cut.1.mp test.1,?_⟩
    cases h : b
    · exact Or.inl rfl
    exact .inr ((Fourth.truth z).mp (Fourth.hard test (cut.2.mpr h)))
  rintro ⟨zero,side⟩
  obtain ⟨lo,hi⟩ := pinned a b _ (List.prefix_refl _)
  obtain ⟨u,ok,valid⟩ := Fourth.realize (z:=Tandem.middle z) (lo.mpr zero)
    (fun x => (Fourth.truth z).mpr (side.resolve_left (by rw [hi.mp x];decide)))
  let w := Assignment.ofFn (φ.encode.length+1) u
  have pass : CNF.eval w φ=true := by
    rw [←CNF.evalTotal_get_internal]
    have original : CNF.evalTotal u φ=true := by
      unfold φ expand translate
      have a : Clause.evalTotal u (clause false 5)=true := by
        cases h : u 5 <;> simp [clause,Clause.evalTotal,Lit.evalTotal,h]
      rw [CNF.evalTotal,List.all_cons,a,Bool.true_and]
      exact (Fourth.reads z dir u).trans ((Fourth.actual ..).mpr ok)
    exact (Scope.standard φ _ u (fun i h => Assignment.ofFn_get _ h)).trans original
  exact ⟨w,⟨⟨φ,rfl,(Assignment.ofFn_length _ _).le,pass⟩,
    (ThreeSAT.Syntax.encode_mem_language_iff _).mpr good⟩,Feasible.Pins.has_prefix u size valid⟩

theorem same_question (dir : Bool) (z : Bits) (a b : Bool) :
    Live (output dir (Fourth.middle z)) (label a b) ↔ Live (send z) [a,b] :=
  (allowed dir z a b).trans (Shared.truth z a b).symm

theorem read_only :
    Fourth.middle∈FP ∧
      (∀ z, Fourth.middle z=Scope.Arity.word (Fourth.input z) ∧
        Elevator.Middle.asks (Fourth.middle z)) ∧
      ∀ dir, output dir∈FP ∧ ∀ z,
        (Live (output dir (Fourth.middle z)) (label false true) ↔ z∈SAT.language) :=
  ⟨Fourth.first_fp,fun z => ⟨rfl,Fourth.asked _⟩,
    fun dir => ⟨(printed dir).1,fun z => by rw [allowed];simp⟩⟩
end Shared.Four

end
end CoastlineQ.Own.Cube.OriginCut.Press
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.Four.printed
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.Four.allowed
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.Four.same_question
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.Four.read_only
