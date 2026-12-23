import FencePanel
import RunSpaceEndpoint
import WallControl

/-! Twenty-eight distinct positions per source bit in the
intervening constant interval of the ACTUAL public input word.
No padding is added after the middle board is given to the solver. -/
namespace KnotRoundTrip.Next.Fence
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open PNP.ClockBridge PNP.TriangleSimulation
open Finset
open scoped Classical
noncomputable section

open Spot.Free (board code)
variable {m : ℕ}
def prefixBits := delimit (Elevator.Middle.wire Elevator.Middle.both) ++ delimit [false]
def rows (w : W) := w.flatMap Residue.fragment
def west (u : Row m) := prefixBits++doubleBits (Residue.fragment false++rows (List.ofFn u))
def middle (m : ℕ) := doubleBits (rows (separator m))
def east (v : Row m) := doubleBits (rows (List.ofFn v))++[false,true]++
  List.replicate (14+14*(3*m)) false
def start (m : ℕ) := 38+28*m
def cuts (m : ℕ) := 28*m
def border (m : ℕ) (i : Fin (cuts m)) : ℤ := ↑(start m+i.val)

theorem row_length (w : W) : (rows w).length=14*w.length := by
  induction w with
  | nil => rfl
  | cons b t ih =>
    change (Residue.fragment b++rows t).length=_
    rw [List.length_append,ih,(Residue.part b).1,List.length_cons];omega
theorem first (u : Row m) : (west u).length=start m := by
  rw [west,List.length_append,doubleBits_length,List.length_append,row_length,List.length_ofFn,
    (Residue.part _).1,show prefixBits.length=10 from rfl,start];omega
theorem second (m : ℕ) : (middle m).length=cuts m := by
  rw [middle,doubleBits_length,row_length,separator,List.length_replicate,cuts];omega

theorem split_at (u v : Row m) : panel u v=west u++(middle m++east v) := by
  have f : code (task u v)=
      Residue.fragment false++(rows (List.ofFn u)++rows (separator m)++rows (List.ofFn v)) := by
    rw [Spot.Free.encoded,task,List.flatMap_append,List.flatMap_append];rfl
  have q : (code (task u v)).length=14+14*(3*m) := by rw [Spot.Free.length,task_length]
  have b (l r : W) : doubleBits (l++r)=doubleBits l++doubleBits r := by
    simp [doubleBits]
  rw [panel,board,NameSwap.panel,Elevator.Middle.board,NameSwap.jobsFor,Elevator.Middle.jobs,q,f]
  have chunk (a t : W) : pair a t=doubleBits a++[false,true]++t := by simp [Complexity.pair,delimit,doubleBits]
  rw [Complexity.pair,Complexity.pair,chunk]
  simp only [west,middle,east,prefixBits,b,List.append_assoc]

theorem once (m : ℕ) : Function.Injective (border m) :=
  fun _ _ h => Fin.ext (Nat.add_left_cancel (Int.ofNat_inj.mp h))

theorem paste (P : OneHead) (u v : Row m) (i : Fin (cuts m)) :
    Tape.Mix P (border m i) true (P.start (panel u u)) (P.start (panel v v)) (P.start (panel u v)) := by
  rw [split_at,split_at,split_at]
  apply Floor.mix_tape P (west u) (west v) (middle m) (east u) (east v) (start m+i.val)
  · rw [first,first]
  · rw [first];omega
  rw [List.length_append,first,second];exact Nat.add_le_add_left i.isLt.le _

end
end KnotRoundTrip.Next.Fence
