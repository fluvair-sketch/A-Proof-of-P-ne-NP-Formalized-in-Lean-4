import OwnCubeOriginFormula

/-! The literal 3-SAT prefix reader observes all current
prefixes as live. One shared suffix reads the requested bit,
and a complete signed request tests equality. -/
namespace CoastlineQ.Own.Cube.OriginCut
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open Coast.Native
open Quant
open scoped Classical
noncomputable section

open _root_.CoastlineQ.Own.Cube.Observation
open Saturation hiding W
open Feedback.Native (demand)
open FinalWeave.Cube (Core)

open Complexity.SAT
open PNP.PrefixLanguage (Live)
open PNP.Weaving (Supply)
open Pairs (Input)
namespace IndexSAT
variable {p : Bits} {n : ℕ} (P : Pairs p n) (x y u v : Input n) (i : Fin n)

theorem room_for : distance p n+(n+n) ≤ (formula P).encode.length := by
  apply le_trans _ (CNF.maxVar_le_encode_length _)
  rw [formula,CNF.maxVar_cons]
  exact (le_max_left _ _).trans (le_max_left _ _)

theorem live_iff :
    Live (formula P).encode (tape P x++flags u v) ↔
      (∀ i, u i=true → x i=true) ∧ (∀ i, v i=true → x i=false) := by
  constructor
  · rintro ⟨w,⟨⟨φ,eq,_,valid⟩,_⟩,tail,all⟩
    have e := CNF.encode_injective eq
    subst φ
    subst w
    rw [List.append_assoc] at valid
    exact (truth P x u v tail).mp valid
  intro good
  have model := (truth P x u v []).mpr good
  rw [List.append_nil] at model
  refine ⟨_,⟨⟨_,rfl,?_,model⟩,
    (ThreeSAT.Syntax.encode_mem_language_iff _).mpr (syntax_ok P).1⟩,List.prefix_refl _⟩
  rw [List.length_append,size,flags,List.length_append,List.length_ofFn,List.length_ofFn]
  exact (room_for P).trans (Nat.le_succ _)

theorem start : Live (formula P).encode (tape P x) := by
  obtain ⟨w,yes,tail,eq⟩ := (live_iff P x (fun _ => false) (fun _ => false)).mpr (by simp)
  exact ⟨w,yes,clear n++tail,by rw [←List.append_assoc];exact eq⟩

theorem test_one : Live (formula P).encode (tape P x++probe i) ↔ x i=true := by
  rw [probe,live_iff]
  simp

theorem test_all : Live (formula P).encode (tape P x++check y) ↔ x=y := by
  rw [check,live_iff]
  constructor
  · rintro ⟨a,b⟩
    funext i
    cases e : y i
    · exact b i (by simp [e])
    exact a i e
  rintro rfl
  simp

def report (s : Supply) (P : Pairs p n) (x : Input n) (z : Bits) :=
  PNP.TriangleSimulation.signature s.reader.level
    (pair (formula P).encode (tape P x++z))

def reply (s : Supply) (P : Pairs p n) (x : Input n) (z : Bits) :=
  s.reader.answers (formula P).encode (tape P x++z)

theorem old (s : Supply) : reply s P x []=true := by
  rw [reply,List.append_nil]
  exact (s.correct ..).mpr (start P x)

theorem one (s : Supply) : reply s P x (probe i)=x i :=
  Bool.eq_iff_iff.mpr ((s.correct ..).trans (test_one P x i))

theorem diagonal (s : Supply) : reply s P x (check y)=true ↔ x=y :=
  (s.correct ..).trans (test_all P x y)

theorem samebit (s : Supply) (valid : p∈Shore.dom) (no : p∉Shore.Q)
    {H R : Bits → Bits} (gives : Query.Gives H) (audit : Crossing.contest R) :
    Feedback.Native.defend R p (Query.result P x i H)=P.row i (!(reply s P x (probe i))) := by
  rw [one]
  exact Query.report P x i valid no gives audit
end IndexSAT

end
end CoastlineQ.Own.Cube.OriginCut
#print axioms CoastlineQ.Own.Cube.OriginCut.IndexSAT.live_iff
#print axioms CoastlineQ.Own.Cube.OriginCut.IndexSAT.one
#print axioms CoastlineQ.Own.Cube.OriginCut.IndexSAT.diagonal
#print axioms CoastlineQ.Own.Cube.OriginCut.IndexSAT.samebit
