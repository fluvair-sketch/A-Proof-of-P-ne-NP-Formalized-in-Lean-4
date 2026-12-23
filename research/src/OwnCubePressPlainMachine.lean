import OwnCubePressControl

/-! One finite-level reader for every actual printed query of the
control family in both directions. It is sound on all inputs but
provably incomplete on a two-bit witness. Thus the test uses the
original observation model without invoking the open collapse. -/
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
open PNP.Transfer (Reader)
variable {E : ℕ}

def oneMore (x w : Bits) := ∃ b : Bool, ThreeSAT.Witness x (w++[b])

theorem one_more_fast :
    {z | oneMore (pairFst z) (pairSnd z)}∈Complexity.P := by
  have test : FPPred (fun z => z∈pairLang ThreeSAT.Witness) :=
    exists_decisionFn_of_mem_P ThreeSAT.pairLang_witness_mem_P
  have bit (b : Bool) : FPPred (fun z => ThreeSAT.Witness (pairFst z) (pairSnd z++[b])) := by
    have w := Cobham.appendFn_mem_FP pairSnd_mem_FP (constFn_mem_FP [b])
    exact (test.comp (mem_FP_pair pairFst_mem_FP w)).of_iff fun _ => mem_pairLang_pair ..
  apply FPPred.mem_P
  refine ((bit false).or (bit true)).of_iff fun z => ?_
  simp [oneMore]

theorem sound {x w : Bits} (a : oneMore x w) : Live x w := by
  obtain ⟨b,h⟩ := a
  exact ⟨_,h,⟨[b],rfl⟩⟩

def print (dir lock : Bool) (E : ℕ) := expand dir lock (E+E) (board E)

theorem full (x y : Input E) (dir lock : Bool) :
    let z := (print dir lock E).encode
    let w := flags x y
    (Live z w ↔ x=y ∨ lock=false) ∧ (oneMore z w ↔ Live z w) := by
  have length : (flags x y).length=E+E := by simp [flags]
  have yes : x=y ∨ lock=false → oneMore (print dir lock E).encode (flags x y) := by
    intro ok
    have lengthBound := enough dir lock (E+E) (board E)
    refine ⟨!lock,⟨_,rfl,?_,?_⟩,(ThreeSAT.Syntax.encode_mem_language_iff _).mpr
      (syntax3 _ _ (Scope.type_reverse dir (board E)))⟩
    · rw [List.length_append,length,List.length_singleton]
      exact Nat.succ_le_succ lengthBound
    rw [print,expand,condition,board,semantic dir (legal E),value x y (!lock) [],gate x y (!lock) []]
    cases lock <;> simp_all
  have only : Live (print dir lock E).encode (flags x y) → x=y ∨ lock=false := by
    intro hit
    cases lock
    · exact .inr rfl
    left
    have small : (flags x y).length≤(example3 E).encode.length := by
      rw [length]
      refine le_trans ?_ (CNF.maxVar_le_encode_length _)
      rw [example3,CNF.maxVar_cons]
      exact (le_max_left _ _).trans (le_max_left _ _)
    have h : sees dir true (board E) (flags x y) := by
      rw [sees,length];exact hit
    have a : fibre (board E) (flags x y) false := by
      rw [fibre,board,verify_press]
      exact (held dir true (legal E) small).mp h
    exact ((real x y false).mp a).resolve_right (by decide)
  exact ⟨⟨only,fun h => sound (yes h)⟩,⟨sound,fun h => yes (only h)⟩⟩

def task : CNF := [[⟨true,1⟩,⟨true,1⟩,⟨true,1⟩]]

theorem missed : Live task.encode [] ∧ ¬oneMore task.encode [] := by
  have legal : task.Is3CNF := by
    intro c h
    obtain rfl := List.mem_singleton.mp h
    rfl
  constructor
  · exact ⟨[false,true],⟨⟨task,rfl,by decide,rfl⟩,
      (ThreeSAT.Syntax.encode_mem_language_iff task).mpr legal⟩,List.nil_prefix⟩
  rintro ⟨b,⟨φ,h,_,yes⟩,_⟩
  have eq := CNF.encode_injective h
  subst φ
  cases b <;> contradiction

def Reads (r : Reader) := ∀ (x w : Bits), r.answers x w=true ↔ oneMore x w

theorem exists_reader : ∃ r : Reader, Reads r ∧ ¬PNP.Transfer.Correct r ∧
    (∀ x w, r.answers x w=true → Live x w) ∧
    ∃ alphabet : List (List ℕ), ∀ x p,
      PNP.TriangleSimulation.signature r.level (pair x p)∈alphabet := by
  obtain ⟨k,dec,ok⟩ := PNP.ClockBridge.captured_of_mem_P_of_sweep
    PNP.ClockBridge.markedSweep one_more_fast
  let r : Reader := ⟨k,dec⟩
  have localRead : Reads r := by
    intro x w
    rw [Reader.answers]
    dsimp only [r]
    rw [ok,decide_eq_true_iff,Set.mem_ofPred,pairFst_pair,pairSnd_pair]
  exact ⟨r,localRead,fun all => missed.2 ((localRead _ _).mp ((all _ _).mpr missed.1)),
    fun _ _ hit => sound ((localRead _ _).mp hit),PNP.Transfer.bounded_observations r⟩

end Plain

end
end CoastlineQ.Own.Cube.OriginCut.Press
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Plain.one_more_fast
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Plain.full
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Plain.missed
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Plain.exists_reader
