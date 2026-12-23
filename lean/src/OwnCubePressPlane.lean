import OwnCubePressCross

/-! Compute the conditioned and unconditioned truth relations
on the same public middle board. All queries after printing
contain only that board and a chosen assignment prefix. The
two new 3-CNFs have the same length. -/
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

variable {p : Bits} {n E : ℕ} (s : Supply) (P : Pairs p n) (z : Bits)

def middle := Scope.Arity.word (Switch.encode P z)
def queryWord (P : Pairs p n) (x y : Input n) := tape P x++check y

def observe (s : Supply) (d lock : Bool) (m w : Bits) :=
  s.reader.answers (expand d lock w.length m).encode w

theorem public_iff (d lock : Bool) (m w : Bits) :
    observe s d lock m w=true ↔ sees d lock m w := s.correct _ _

theorem poly (d lock : Bool) :
    FPPred (fun z => observe s d lock (pairFst z) (pairSnd z)=true) := by
  have eq := Own.Source.supply ⟨s⟩
  have legal : PNP.PrefixLanguage.language ∈ Complexity.P :=
    eq.symm ▸ PNP.PrefixLanguage.mem_NP
  have dec : FPPred (fun a => a∈PNP.PrefixLanguage.language) := exists_decisionFn_of_mem_P legal
  refine (dec.comp (mem_FP_pair (printer d lock) pairSnd_mem_FP)).of_iff (fun x => ?_)
  rw [PNP.PrefixLanguage.language,mem_pairLang_pair]
  exact (s.correct _ _).symm

theorem shape : Scope.valid (Switch.encode P z) :=
  ⟨_,Switch.printed P z,Switch.legal P (Switch.target z)⟩

theorem range (x y : Input n) : (queryWord P x y).length≤(Switch.encode P z).length := by
  rw [queryWord,Switch.full_size,Switch.printed]
  exact Switch.enough ..

theorem exact_read (x y : Input n) (d lock : Bool) :
    observe s d lock (middle P z) (queryWord P x y)=true ↔
      Live (Switch.encode P z) (request lock (queryWord P x y)) := by
  have small := range P z x y
  rw [public_iff,middle,Switch.printed]
  rw [Switch.printed] at small
  exact held _ _ (Switch.legal P (Switch.target z)) small

theorem free_bit (x y : Input n) (d : Bool) :
    observe s d false (middle P z) (queryWord P x y)=true ↔ x=y ∨ z∈SAT.language :=
  (exact_read s P z x y d false).trans (Switch.meaning P x y z)

theorem locked_bit (x y : Input n) (d : Bool) :
    observe s d true (middle P z) (queryWord P x y)=true ↔ x=y :=
  (exact_read s P z x y d true).trans (Switch.closed P x y z)

theorem support (x y : Input n) (d lock : Bool) :
    let m := middle P z
    let w := queryWord P x y
    (observe s d lock m w=true ↔ verify m (request lock w)) ∧
    (observe s d lock m w=true ↔ Live (translate lock w.length (Scope.source (Switch.encode P z))).encode w) ∧
    Scope.Arity.reprint (Scope.readWidth m) (expand d lock w.length m)=
      Scope.Arity.reprint (Scope.readWidth m) (translate lock w.length (Scope.source (Switch.encode P z))) := by
  have small := range P z x y
  dsimp only
  rw [public_iff,middle,Switch.printed,Scope.decoded_input (Switch.legal P (Switch.target z))]
  rw [Switch.printed] at small
  exact two_orders d lock (Switch.legal P (Switch.target z)) small

def plane (d lock : Bool) (f : Slot E → Input n) : Square E :=
  Matrix.of fun i j => if observe s d lock (middle P z) (queryWord P (f i) (f j)) then 1 else 0

theorem before (d : Bool) (f : Slot E → Input n) :
    plane s P z d false f=Refund.answers s P z f (n+n) := by
  ext i j
  have eq : observe s d false (middle P z) (queryWord P (f i) (f j))=
      Switch.response s P (f i) (f j) z (n+n) := by
    apply Bool.eq_iff_iff.mpr
    rw [free_bit,Switch.before _ _ _ _ _ le_rfl,List.take_of_length_le (len _).le,diagonal]
  simp only [plane,Refund.answers,Matrix.of_apply,eq]

theorem after (d : Bool) (f : Slot E → Input n) :
    plane s P z d true f=Refund.answers s P z f (n+n+1) := by
  ext i j
  have eq : observe s d true (middle P z) (queryWord P (f i) (f j))=
      Switch.response s P (f i) (f j) z (n+n+1) := by
    apply Bool.eq_iff_iff.mpr
    rw [locked_bit,Switch.after _ _ _ _ _ (Nat.lt_succ_self _)]
  simp only [plane,Refund.answers,Matrix.of_apply,eq]

end
end CoastlineQ.Own.Cube.OriginCut.Press
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.poly
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.exact_read
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.support
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.before
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.after
