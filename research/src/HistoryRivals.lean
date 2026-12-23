import HistoryBill
import HistoryReflect
import HistoryVolume

set_option maxHeartbeats 60000
namespace Elevator.Volume
open Finset KnotRoundTrip.Next Elevator.History Horizontal
open PNP.ClockBridge PNP.TriangleSimulation
open scoped Classical
noncomputable section
open Wall
variable {k : ℕ} (D : Tester) (u : Inside.Data k)
    (i : Fin (Inside.cuts k))
def trace (j : ℕ) := Tape.trail (D.P k) (wall k i) j ((D.P k).start (Wall.input u u))
def pool (j : ℕ) := survivors (history (D.P k) (D.time k) i) (trace D u i j)
def bits (j : ℕ) := packets (P:=D.P k) (word D.tm (D.S (N k)))
  (history (D.P k) (D.time k) i) (wall k i) ((D.P k).start (Wall.input u u)) j

theorem raw (j : ℕ) (t : j≤D.time k u) :
    trace D u i j <+: history (D.P k) (D.time k) i u := earlier _ _ _ t

theorem faithful (j : ℕ) (t : j≤D.time k u) (v : Inside.Data k) :
    bits D u i j <+: binary D i v ↔ trace D u i j <+: history (D.P k) (D.time k) i v := by
  constructor
  · intro pre
    obtain ⟨q,e⟩ := raw D u i j t
    exact partial_reflect _ (Wall.sep (D.sound k) i) u v [] (trace D u i j) q
      (history (D.P k) (D.time k) i v) e rfl
      (reflect (M:=D.tm) (S:=D.S (N k))
        (u:=prune (history (D.P k) (D.time k) i) [] (trace D u i j))
        (v:=reduced (history (D.P k) (D.time k) i) v) pre)
  · intro pre
    obtain ⟨q,e⟩ := partial_map (history (D.P k) (D.time k) i) (v:=v) pre
    let label : Fin (D.P k).states → Digits := word D.tm (D.S (N k))
    have out := congrArg (List.flatMap label) e
    rw [List.flatMap_append] at out
    exact ⟨q.flatMap label,out⟩

theorem same (j : ℕ) (t : j≤D.time k u) :
    survivors (binary D i) (bits D u i j)=pool D u i j := by
  ext v
  rw [inside,pool,inside,faithful D u i j t]

theorem member (j : ℕ) (t : j≤D.time k u) : u∈pool D u i j :=
  (inside _ _ _).mpr (raw D u i j t)

theorem decrease : Antitone (pool D u i) := by
  intro a b le v p
  exact (inside _ _ _).mpr ((earlier _ _ _ le).trans ((inside _ _ _).mp p))

theorem start_pool : pool D u i 0=univ := by
  ext v
  rw [pool,inside]
  exact iff_of_true List.nil_prefix (mem_univ _)

theorem final_pool : pool D u i (D.time k u)={u} := by
  ext v
  rw [pool,inside,mem_singleton]
  exact ⟨fun p => (Wall.sep (D.sound k) i u v p).symm,by rintro rfl;exact List.prefix_rfl⟩

end
end Elevator.Volume
#print axioms Elevator.Volume.same
#print axioms Elevator.Volume.final_pool
