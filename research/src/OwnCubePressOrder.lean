import OwnCubePressPlane

/-! Project the actual support of the Boolean control, or pin
it before projection. This operation is separate from the
lossless public arity board. The theorem compares both orders
with two equal-length, printed formulas on that same board. -/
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

variable {p : Bits} {n : ℕ} (s : Supply) (P : Pairs p n) (z : Bits) (x y : Input n)

theorem true_control :
    Live (Switch.encode P z) (queryWord P x y++[true]) ↔ z∈SAT.language := by
  rw [queryWord,Switch.printed,(Switch.canonical z).2]
  constructor
  · rintro ⟨w,⟨⟨φ,e,_,model⟩,_⟩,tail,eq⟩
    have id := CNF.encode_injective e
    subst φ
    subst w
    rw [List.append_assoc _ [true] tail,Switch.at_gate] at model
    exact (Switch.activated _).mp ⟨_,model.2,rfl⟩
  intro sat
  obtain ⟨w,eval,yes⟩ := (Switch.activated _).mpr sat
  have extend : [true] <+: w := by
    cases w with
    | nil => contradiction
    | cons c w =>
      change c=true at yes
      subst c
      exact ⟨w,rfl⟩
  obtain ⟨rest,spelling⟩ := extend
  apply Switch.extendible (z:=(tape P x++check y)++w) (Switch.legal P (Switch.target z)) _
    ⟨rest,by rw [List.append_assoc,spelling]⟩
    ((Switch.at_gate ..).mpr ⟨.inr yes,eval⟩)
  rw [List.length_append,Switch.full_size,List.length_singleton]
  exact Nat.succ_le_succ (Switch.enough ..)

def fibre (board w : Bits) : Bool → Prop := fun g => verify board (w++[g])

/-- Existential projection pulled back to the old question type. -/
def suppress (R : Bool → Prop) : Bool → Prop := fun _ => ∃ b, R b

/-- Require the same control value before or after projection. -/
def pin (R : Bool → Prop) : Bool → Prop := fun b => b=false ∧ R b

def firstP (board w : Bits) := pin (suppress (fibre board w)) false
def firstNP (board w : Bits) := suppress (pin (fibre board w)) false

theorem actual_fibre :
    let f := fibre (middle P z) (queryWord P x y)
    (f false ↔ x=y) ∧ (f true ↔ z∈SAT.language) := by
  dsimp only [fibre,middle,queryWord]
  rw [verify_press,verify_press]
  exact ⟨Switch.closed ..,true_control ..⟩

theorem crossed :
    let m := middle P z
    let w := queryWord P x y
    (firstP m w ↔ x=y ∨ z∈SAT.language) ∧
    (firstNP m w ↔ x=y) ∧
    (firstP m w ∧ ¬firstNP m w ↔ x≠y ∧ z∈SAT.language) := by
  dsimp only
  obtain ⟨zero,one⟩ := actual_fibre P z x y
  have left : firstP (middle P z) (queryWord P x y) ↔ x=y ∨ z∈SAT.language := by
    rw [firstP,pin,suppress,and_iff_right rfl]
    constructor
    · rintro ⟨g,h⟩
      cases g
      · exact .inl (zero.mp h)
      exact .inr (one.mp h)
    rintro (same|sat)
    · exact ⟨false,zero.mpr same⟩
    exact ⟨true,one.mpr sat⟩
  have right : firstNP (middle P z) (queryWord P x y) ↔ x=y := by
    constructor
    · rintro ⟨_,rfl,ok⟩
      exact zero.mp ok
    exact fun eq => ⟨false,rfl,zero.mpr eq⟩
  refine ⟨left,right,?_⟩
  rw [left,right]
  tauto

theorem physical (d e : Bool) :
    let m := middle P z
    let w := queryWord P x y
    (observe s d false m w=true ↔ firstP m w) ∧
    (observe s e true m w=true ↔ firstNP m w) ∧
    (expand d false w.length m).encode.length=(expand d true w.length m).encode.length := by
  obtain ⟨left,right,_⟩ := crossed P z x y
  exact ⟨(free_bit s P z x y d).trans left.symm,
    (locked_bit s P z x y e).trans right.symm,(balanced d _ _).symm⟩

end
end CoastlineQ.Own.Cube.OriginCut.Press
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.true_control
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.actual_fibre
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.crossed
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.physical
