import Std

/-! A finite certificate on low bits, evaluated by the Lean kernel.
The candidate lists only accelerate the search. Correctness and coverage
are checked independently of how these lists were found. -/
namespace BarrierRoundTrip.Residue

def candidates : Nat → List Nat
  | 1 => [0]
  | 2 => [1]
  | 4 => [7,0,1,2,3,4,5,6]
  | 5 => [15,0,1,6,7,8,2,4,3,5]
  | 6 => [0,15,17,30,2,13,7,8,6,9,16,31,3,12,5,10,1,14]
  | 7 => [0,61,34,5,27,4,63,35,6,1,44,19,25,9,2]
  | 8 => [0,127,62,1,33,34,98,6]
  | 9 => [12,19,37,38,13,122,80,79,7,8,18,41,4,6,9,11]
  | 10 => [0,1,2,3]
  | 11 => [0,2]
  | _ => []

/-- For degree one the distance from the right endpoint, divided by
two, is t(d+1)-v. At degree two add 2z²-z where z is half the radius. -/
def ok (M b v d t : Nat) : Bool :=
  let z := b+8*d
  let s := t*(d+1)+M-v
  let h := (s+2*z*z+M-z%M)%M
  ((s%M &&& ((2*z)%M)) != s%M) &&
    ((h &&& ((2*z*(2*z))%M)) != h)

def fits (k b v d : Nat) : Bool :=
  [8,4,2,6,1,3,5,7].all (ok (2^k) b v d)

def search (k b v : Nat) : Bool :=
  (candidates k).any fun j => fits k b v (2*j+v%2)

def cover : Nat → Nat → Nat → Nat → Bool
  | 0,k,b,v => search k b v
  | n+1,k,b,v => search k b v ||
    (cover n (k+1) b v &&
     cover n (k+1) (b+2^k) v &&
     cover n (k+1) b (v+2^k) &&
     cover n (k+1) (b+2^k) (v+2^k))

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 4096 in
theorem checked : cover 11 0 0 0 = true := by decide +kernel

end BarrierRoundTrip.Residue

#print axioms BarrierRoundTrip.Residue.checked
