import DenseRate

/-! The input tape of the machine contains all the flags, the mode,
the first column in the actual paired encoding and the second column.
The only observation subtracted in the bound is the space used on
writable tapes, via the standard fixed-length simulation. -/
namespace KnotRoundTrip.Next.Dense
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open scoped Classical
noncomputable section
variable {k : ℕ}

def head : W := delimit (Elevator.Middle.wire Elevator.Middle.both) ++ delimit [false]
def tail (k : ℕ) : W := [false,true] ++ List.replicate (size k) false
def left (u : Table k) := head ++ doubleBits (half u).encode
def wall (k : ℕ) := doubleBits (center k).encode
def right (v : Table k) := doubleBits (half (neg v)).encode ++ tail k

theorem unfolded (u v : Table k) :
    input u v=head ++ (doubleBits (raw u v) ++ tail k) := by
  have h (x : W) : delimit x=doubleBits x++[false,true] := by
    simp [delimit,doubleBits]
  simp only [input,NameSwap.panel,NameSwap.jobsFor,Elevator.Middle.board,
    Elevator.Middle.jobs,pair,h,head,tail,total,List.append_assoc]

theorem pieces (u v : Table k) : input u v=left u ++ (wall k ++ right v) := by
  have d (x y : W) : doubleBits (x++y)=doubleBits x++doubleBits y := by
    simp only [doubleBits,List.flatMap_append]
  simp only [unfolded,raw,formula,CNF.encode_append,d,left,wall,right,List.append_assoc]

theorem header : head.length=10 := rfl

theorem length (u v : Table k) : (input u v).length=boardSize k := by
  rw [unfolded,List.length_append,List.length_append,header,doubleBits_length,total,tail,
    List.length_append,List.length_replicate,boardSize]
  simp only [List.length_cons,List.length_nil];omega

theorem space (k : ℕ) : (center k).encode.length=10*gapCount k+192*k^3+128*k^2 := by
  rw [center,CNF.encode_append,List.length_append,gap_size,paid];omega

def cnf (k : ℕ) : Printed SAT.language (Table k) (size k) (center k).encode.length where
  input := raw
  left := fun u => (half u).encode
  gap := (center k).encode
  right := fun v => (half (neg v)).encode
  first := side k
  same := half_size
  space := le_rfl
  concat := fun _ _ => by simp only [raw,formula,CNF.encode_append]
  length := total
  truth := unequal

def panel (s : Bool) (k : ℕ) :
    Printed (Spot.problem s) (Table k) (boardSize k) (2*(center k).encode.length) where
  input := input
  left := left
  gap := wall k
  right := right
  first := 10+2*side k
  same := fun u => by rw [left,List.length_append,header,doubleBits_length,half_size]
  space := (doubleBits_length _).ge
  concat := pieces
  length := length
  truth := fun u v => (meaning s u v).2.2.1

end
end KnotRoundTrip.Next.Dense
