import OwnCubePressMarkers

/-! The very same two-state failures disappear at one fixed higher
level for all E simultaneously. The separator scans the final
paired word. It has no advice about the source assignments or E. -/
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
open PNP.TriangleSimulation (signature signature_refines)
variable {E : ℕ}

theorem classify (x y : Input E) : clear (send (Binary.code x y)) ↔ x=y := by
  rw [sent]
  obtain ⟨read,found⟩ := read_all (legal_board (Binary.code x y))
  constructor
  · intro ok
    funext i
    obtain ⟨j,lo,hx⟩ := found (markAt i (x i)) ((describe ..).mpr
      (.inr (.inr (.inl ⟨i,rfl⟩))))
    obtain ⟨k,hi,hy⟩ := found (markAt i (y i)) ((describe ..).mpr
      (.inr (.inr (.inr ⟨i,rfl⟩))))
    have eq := ok j lo k hi
    rw [hx,hy] at eq
    exact eq rfl
  rintro rfl j _ k _ same
  rw [correct_sign x (read j),correct_sign x (read k),same]

def SubsetReader (r : Reader) := ∀ E, ∀ x y : Input E,
  answer r (Binary.code x y)=true ↔ Live (send (Binary.code x y)) [false,true]

theorem program :
    ∃ r : Reader, 2<r.level ∧ SubsetReader r ∧
      ∀ E, ∀ x y : Input E, answer r (Binary.code x y)=true ↔ x=y := by
  have p := clear_fp.comp pairFst_mem_FP
  obtain ⟨k,dec,ok⟩ := PNP.ClockBridge.captured_of_mem_P_of_sweep PNP.ClockBridge.markedSweep p.mem_P
  let r : Reader := ⟨k,dec⟩
  have law (E) (x y : Input E) : answer r (Binary.code x y)=true ↔ x=y := by
    change dec (signature k (request (Binary.code x y)))=true ↔ _
    rw [ok,decide_eq_true_iff]
    change clear (pairFst (pair _ _)) ↔ _
    rw [pairFst_pair,classify]
  have works : SubsetReader r := by
    intro E x y
    rw [law,Shared.truth,Binary.truth]
    simp
  refine ⟨r,?_,works,law⟩
  by_contra! low
  obtain ⟨x,y,ne,all⟩ := Binary.two (E:=3) le_rfl
  exact (Binary.fails (x:=x) (y:=y) ⟨Ne.symm ne,all⟩ r low).elim
    (fun h => h (works _ _ _)) (fun h => h (works _ _ _))

theorem upper :
    ∃ K, 2<K ∧ ∀ k≥K, ∀ E, ∀ x y : Input E,
      x≠y → view k (Binary.code x x)≠view k (Binary.code y x) := by
  obtain ⟨r,high,_,ok⟩ := program
  refine ⟨r.level,high,fun k large E x y ne eq => ?_⟩
  exact ne (((ok E y x).mp ((Shared.same large eq).symm.trans ((ok E x x).mpr rfl))).symm)
end Shared.Scan

end
end CoastlineQ.Own.Cube.OriginCut.Press
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.Scan.classify
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.Scan.program
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.Scan.upper
