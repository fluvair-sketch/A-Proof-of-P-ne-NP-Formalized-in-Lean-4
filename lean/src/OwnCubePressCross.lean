import OwnCubePressBoard

/-! Prove that conditioning, printing, and exposure all use
the original witness relation. The only prefix inputs are the
public request words; the source formula is used solely in the
correctness theorem. -/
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

variable {φ : CNF} {u w : Bits} (d lock : Bool)

def request (lock : Bool) (w : Bits) := if lock then w++[false] else w

def sees (d lock : Bool) (middle w : Bits) :=
  Live (expand d lock w.length middle).encode w

def verify (middle w : Bits) := ∃ v, Scope.Arity.permits middle v ∧ w <+: v

theorem verify_press (x w : Bits) :
    verify (Scope.Arity.word x) w ↔ Live x w := by
  simp only [verify,Scope.Arity.tests,Live]

theorem extend_zero (a : w <+: u) (bit : Assignment.get u w.length=false) :
    w++[false] <+: u++[false] := by
  obtain ⟨c,rfl⟩ := a
  cases c with
  | nil => simp
  | cons b c =>
    rw [Assignment.get,List.getElem?_append_right le_rfl,Nat.sub_self] at bit
    change b=false at bit
    subst b
    exact ⟨c++[false],by simp [List.append_assoc]⟩

theorem semantic (d : Bool) (good : φ.Is3CNF) (v : Bits) :
    CNF.eval v (Scope.reverse d (Scope.Arity.word φ.encode))=CNF.eval v φ := by
  rw [←CNF.evalTotal_get_internal,←CNF.evalTotal_get_internal,Scope.reverses,
    Scope.Arity.reconstructed,Scope.decoded_input good]

theorem enough (d lock : Bool) (k : ℕ) (middle : Bits) :
    k≤(expand d lock k middle).encode.length := by
  refine le_trans ?_ (CNF.maxVar_le_encode_length _)
  rw [expand,translate,CNF.maxVar_cons]
  exact (le_max_left _ _).trans (le_max_left _ _)

theorem held (good : φ.Is3CNF) (room : w.length≤φ.encode.length) :
    sees d lock (Scope.Arity.word φ.encode) w ↔ Live φ.encode (request lock w) := by
  let m := Scope.Arity.word φ.encode
  let G := expand d lock w.length m
  constructor
  · rintro ⟨v,⟨⟨ψ,e,_,ok⟩,_⟩,pre⟩
    have same : G=ψ := CNF.encode_injective e
    subst ψ
    have law := (condition lock w.length (Scope.reverse d m) v).mp ok
    have source := (semantic d good v).symm.trans law.1
    cases lock with
    | false => exact Switch.extendible good (room.trans (Nat.le_succ _)) pre source
    | true =>
      have yes : CNF.eval (v++[false]) φ=true :=
        (CNF.eval_append_replicate_false v 1 _).trans source
      apply Switch.extendible good _ (extend_zero pre (law.2 rfl)) yes
      rw [List.length_append,List.length_singleton]
      exact Nat.succ_le_succ room
  rintro ⟨v,⟨⟨ψ,e,_,ok⟩,_⟩,pre⟩
  have eq := CNF.encode_injective e
  subst ψ
  have sub : w <+: request lock w := by cases lock <;> simp [request]
  refine Switch.extendible (syntax3 lock w.length (Scope.type_reverse d m))
    ((enough d lock w.length m).trans (Nat.le_succ _)) (sub.trans pre) ?_
  apply (condition ..).mpr
  refine ⟨(semantic d good v).trans ok,fun yes => ?_⟩
  subst lock
  obtain ⟨tail,rfl⟩ := pre
  change Assignment.get ((w++[false])++tail) w.length=false
  rw [List.append_assoc,Assignment.get,List.getElem?_append_right le_rfl,
    Nat.sub_self]
  rfl

theorem two_orders (good : φ.Is3CNF) (room : w.length≤φ.encode.length) :
    let m := Scope.Arity.word φ.encode
    let k := Scope.readWidth m
    (sees d lock m w ↔ verify m (request lock w)) ∧
    (sees d lock m w ↔ Live (translate lock w.length φ).encode w) ∧
    Scope.Arity.reprint k (expand d lock w.length m)=
      Scope.Arity.reprint k (translate lock w.length φ) := by
  have congr := commute d lock w.length good
  refine ⟨(held d lock good room).trans (verify_press _ _).symm,?_,congr.2⟩
  let m := Scope.Arity.word φ.encode
  have one := syntax3 lock w.length (Scope.type_reverse d m)
  have two := syntax3 lock w.length good
  have source : w.length≤(translate lock w.length φ).encode.length := by
    refine le_trans ?_ (CNF.maxVar_le_encode_length _)
    rw [translate,CNF.maxVar_cons]
    exact (le_max_left _ _).trans (le_max_left _ _)
  constructor
  · rintro ⟨v,⟨⟨ψ,e,_,ok⟩,_⟩,pre⟩
    have eq := CNF.encode_injective e
    subst ψ
    apply Switch.extendible two (source.trans (Nat.le_succ _)) pre
    rw [←CNF.evalTotal_get_internal,←congr.1,CNF.evalTotal_get_internal]
    exact ok
  rintro ⟨v,⟨⟨ψ,e,_,ok⟩,_⟩,pre⟩
  have eq := CNF.encode_injective e
  subst ψ
  apply Switch.extendible one ((enough d lock _ m).trans (Nat.le_succ _)) pre
  rw [←CNF.evalTotal_get_internal]
  exact (congr.1 _).trans ((CNF.evalTotal_get_internal _ _).trans ok)

end
end CoastlineQ.Own.Cube.OriginCut.Press
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.held
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.two_orders
