import OwnCubePressLast

/-! On the same labelled family with the cofinal all-degree lower
bound, a single fixed reader answers every two-bit query and
satisfies both batch laws. It explicitly fails global correctness. -/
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

namespace Shared.Scan
open PNP.Transfer (Reader)
open PNP.Weaving (Batch Active)
open _root_.Weave.Anchored (Rows Accepts)
open PNPBlueprint.FixedAlternation.NativeSafety (nativeStepWordEq_FP)
variable {E : ℕ} {r : Reader} {u : Rows}

def test (q : Bits) := pairSnd q=[false,false] ∨
  (pairSnd q=[false,true] ∧ clear (pairFst q))

theorem fast : FPPred test :=
  (nativeStepWordEq_FP pairSnd_mem_FP (constFn_mem_FP _)).or
    ((nativeStepWordEq_FP pairSnd_mem_FP (constFn_mem_FP _)).and (clear_fp.comp pairFst_mem_FP))

def Four (r : Reader) :=
  ∀ E, ∀ x y : Input E, ∀ a b : Bool, r.answers (send (Binary.code x y)) [a,b]=true ↔
    Live (send (Binary.code x y)) [a,b]

theorem realize : ∃ r : Reader, Four r ∧ 2<r.level ∧ ¬PNP.Transfer.Correct r := by
  obtain ⟨k,dec,ok⟩ := PNP.ClockBridge.captured_of_mem_P_of_sweep
    PNP.ClockBridge.markedSweep fast.mem_P
  let r : Reader := ⟨k,dec⟩
  have control (z p) : r.answers z p=true ↔ p=[false,false] ∨
      (p=[false,true] ∧ clear z) := by
    rw [Reader.answers]
    dsimp only [r]
    rw [ok,decide_eq_true_iff]
    change test (pair z p) ↔ _
    rw [test,pairFst_pair,pairSnd_pair]
  have read : Four r := by
    intro n x y a b
    rw [control,classify,Shared.truth,Binary.truth]
    cases a <;> cases b <;> simp
  refine ⟨r,read,?_,?_⟩
  · by_contra! low
    obtain ⟨x,y,distinct,unseen⟩ := Binary.two (E:=3) le_rfl
    exact (Binary.fails (x:=x) (y:=y) ⟨Ne.symm distinct,unseen⟩ r low).elim
      (fun h => h (read 3 x x false true)) (fun h => h (read 3 y x false true))
  intro global
  have forced := (control _ _).mp ((global _ _).mpr Plain.missed.1)
  simp at forced

theorem both (read : Four r) (legal : Accepts u) (L : Layout) (x y : Input E) (mode : Bool) :
    Protects r u (group L (Binary.code x y) mode) := by
  have a := read E x y false true
  have b := read E x y false false
  rw [Shared.truth,Binary.truth] at a b
  by_cases same : x=y
  · have hit := a.mpr ⟨rfl,.inr same⟩
    intro _
    refine (selected legal r _).mpr ⟨L.a,?_,(live_a L _ _).mpr ((Binary.truth ..).mpr same)⟩
    simp [PNP.Weaving.first,group,at_a,hit]
  intro active
  cases mode
  · exact (same ((Binary.truth ..).mp ((exists_active L _).mp active))).elim
  have miss : r.answers (send (Binary.code x y)) [false,true]=false := by
    rw [Bool.eq_false_iff,Ne,a]
    simp [same]
  have hit := b.mpr ⟨rfl,.inl rfl⟩
  refine (selected legal r _).mpr ⟨L.b,?_,(live_b L _ _).mpr rfl⟩
  simp [PNP.Weaving.first,group,at_a,at_b,miss,hit]

theorem shared :
    ∃ r : Reader, 2<r.level ∧ ¬PNP.Transfer.Correct r ∧ Four r ∧
    (∀ u : Rows, Accepts u → ∀ L E, ∀ x y : Input E, ∀ mode,
      Protects r u (group L (Binary.code x y) mode)) ∧
    ∀ U, ∃ n≥U, Binary.BlindAt n ∧ ∀ b,
      (Binary.After (3*n) b ↔ 1≤b) ∧ (Binary.Before (3*n) b ↔ 3*n≤b) := by
  obtain ⟨r,read,high,failed⟩ := realize
  obtain ⟨_,_,_,sizes⟩ := Binary.net
  refine ⟨r,high,failed,read,fun _ legal L _ => both read legal L,fun U => ?_⟩
  obtain ⟨n,big,_,blind,_,price⟩ := sizes U
  exact ⟨n,big,blind,price⟩
end Shared.Scan

end
end CoastlineQ.Own.Cube.OriginCut.Press
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.Scan.realize
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.Scan.both
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.Scan.shared
