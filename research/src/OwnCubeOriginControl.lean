import OwnCubeOriginEndpoint

/-! Unconditional control. Every raw prefix of every index formula
in this construction is live exactly when it is already accepted as
a SAT witness, with the original default-false convention. One
fixed polynomial reader therefore suffices for every such formula. -/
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
open PNP.Transfer (Reader)
open PNP.Weaving (Supply)
namespace IndexSAT
variable {p : Bits} {n : ℕ} {x y : Bits} (P : Pairs p n)

theorem before_flag (extendsWord : x <+: y) {a b : ℕ} (early : b<a)
    (sign : Bool) (good : Clause.eval y [⟨false,a⟩,⟨sign,b⟩,⟨sign,b⟩]=true) :
    Clause.eval x [⟨false,a⟩,⟨sign,b⟩,⟨sign,b⟩]=true := by
  by_cases haveA : a<x.length
  · obtain ⟨z,rfl⟩ := extendsWord
    simpa only [Clause.eval,List.any_cons,List.any_nil,Lit.eval,Assignment.get,
      List.getElem?_append_left haveA,List.getElem?_append_left (early.trans haveA)] using good
  simp [Clause.eval,Lit.eval,Assignment.get,List.getElem?_eq_none (le_of_not_gt haveA)]

theorem hereditary (extendsWord : x <+: y)
    (ok : CNF.eval y (formula P)=true) : CNF.eval x (formula P)=true := by
  rw [CNF.eval,List.all_eq_true] at ok ⊢
  intro c m
  have good := ok c m
  rw [formula,List.mem_cons,List.mem_append] at m
  rcases m with rfl|a|a
  · cases h : Assignment.get x (distance p n+(n+n)) <;> simp [room,Clause.eval,Lit.eval,h]
  · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp a
    exact before_flag extendsWord ((within P i).trans_le (Nat.le_add_right ..)) (sign P i) good
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp a
  exact before_flag extendsWord ((within P i).trans_le (Nat.le_add_right ..)) (!(sign P i)) good

theorem direct (w : Bits) :
    Live (formula P).encode w ↔ ThreeSAT.Witness (formula P).encode w := by
  constructor
  · rintro ⟨z,⟨⟨φ,eq,price,model⟩,syntaxOK⟩,le⟩
    have same := CNF.encode_injective eq
    subst φ
    exact ⟨⟨_,rfl,le.length_le.trans price,hereditary P le model⟩,syntaxOK⟩
  intro yes
  exact ⟨w,yes,List.prefix_refl _⟩

def Handles (r : Reader) :=
  ∀ {p : Bits} {n : ℕ} (P : Pairs p n) (w : Bits),
    r.answers (formula P).encode w=true ↔ Live (formula P).encode w

theorem simple : ∃ r : Reader, Handles r ∧
    ∀ φ w, r.answers φ w=true ↔ ThreeSAT.Witness φ w := by
  obtain ⟨k,decode,ok⟩ := PNP.ClockBridge.captured_of_mem_P_of_sweep
    PNP.ClockBridge.markedSweep ThreeSAT.pairLang_witness_mem_P
  let r : Reader := ⟨k,decode⟩
  have correct (φ w) : r.answers φ w=true ↔ ThreeSAT.Witness φ w := by
    rw [PNP.Transfer.Reader.answers]
    dsimp only [r]
    rw [ok,decide_eq_true_iff,mem_pairLang_pair]
  exact ⟨r,fun P w => (correct _ _).trans (direct P w).symm,correct⟩

theorem same_answers (s : Supply) {r : Reader} (control : Handles r) (w : Bits) :
    s.reader.answers (formula P).encode w=r.answers (formula P).encode w :=
  Bool.eq_iff_iff.mpr ((s.correct _ _).trans (control P w).symm)

theorem same_sets (s : Supply) {r : Reader} (control : Handles r)
    {E : ℕ} (f : PNP.Replay.Slot E → Pairs.Input n) (k : ℕ) (i : PNP.Replay.Slot E) :
    possible s P f k i=Finset.univ.filter (fun j : PNP.Replay.Slot E =>
      r.answers (formula P).encode (tape P (f i)++(check (f j)).take k)=true) := by
  ext j
  simp only [possible,Finset.mem_filter,reply,same_answers P s control]

end IndexSAT

end
end CoastlineQ.Own.Cube.OriginCut
#print axioms CoastlineQ.Own.Cube.OriginCut.IndexSAT.direct
#print axioms CoastlineQ.Own.Cube.OriginCut.IndexSAT.simple
#print axioms CoastlineQ.Own.Cube.OriginCut.IndexSAT.same_sets
