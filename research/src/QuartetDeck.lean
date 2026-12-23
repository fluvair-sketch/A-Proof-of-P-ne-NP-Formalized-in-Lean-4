import QuartetRows

/-! The four-row construction on the eleven effective column types. The cases use at most three control bits, two controls and one private label, one control and two private labels, or three private labels. -/
namespace KnotRoundTrip.Next.AnyTicket.Quartet
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Shore
open scoped Classical
noncomputable section
variable {n m i j k : ℕ} {φ ψ : CNF} {a b u v : TotalAssignment} {x y z w : W}

local instance lawful (s : Roll) : Decidable (validRow s) := by
  rcases s with ⟨w,_|q⟩
  · exact isTrue (fun _ h => by contradiction)
  exact decidable_of_iff (w.2.2≠q.2.2)
    (by simp [validRow])
local instance empty (s : Roll) (l : Label) : Decidable (vacant s l) := by
  cases l <;> unfold vacant <;> infer_instance
local instance coverTest (d : Deck) (x y z : Label) : Decidable (covers d x y z) := by
  unfold covers ready agree good
  infer_instance

def plain (p : Key) : Roll := (p,none)
def centre (c : Bool) : Deck :=
  four (plain (false,false,c)) (plain (false,true,!c))
    (plain (true,false,!c)) (plain (true,true,c))
def single (q : Key) := centre (!(q.1 ^^ q.2.1 ^^ q.2.2))
def different (q r : Key) :=
  let a := q.1
  let b := q.2.1
  let c := r.1
  let d := r.2.1
  let u := q.2.2
  let v := r.2.2
  let alt : Bool → Bool → Bool → Roll :=
    fun i j k => if a=c then plain (!i,j,k) else plain (i,!j,k)
  four (plain (a,b,!u)) (plain (c,d,!v)) (alt a b u) (alt c d v)
def parallel (i : Fin 3) (q r : Key) : Deck :=
  let a := q.1
  let b := q.2.1
  let x : Bool → Key := if i=1 then (fun k => (!a,b,k)) else (fun k => (a,!b,k))
  let y : Bool → Key := if i=1 then (fun k => (a,!b,k)) else (fun k => (!a,b,k))
  four (x (!q.2.2),some q) (x (!r.2.2),some r) (plain (y false)) (plain (y true))
def two (i : Fin 3) (q r : Key) : Deck :=
  if q=r then single q else if same2 q r then parallel i q r else different q r

abbrev Root := Bool × Bool
def base (p : Key) : Root := (p.1,p.2.1)
def unused (p q r : Key) : Root :=
  let free := fun u : Root => u≠base p ∧ u≠base q ∧ u≠base r
  if free (false,false) then (false,false) else
  if free (false,true) then (false,true) else
  if free (true,false) then (true,false) else (true,true)
def three (p q r : Key) : Deck :=
  let z := unused p q r
  let h := fun w : Key => ((z.1,z.2,!w.2.2),some w)
  let d := plain (z.1,z.2,false)
  four (h p) (if q=p then d else h q) (if r=p ∨ r=q then d else h r) d

set_option maxHeartbeats 10000000 in
theorem first : ∀ (c : Bool) (u v w : Fin 3), covers (centre c) (ctrl u) (ctrl v) (ctrl w) := by
  decide +kernel
set_option maxHeartbeats 10000000 in
theorem second : ∀ (u v : Fin 3) (p : Key), covers (single p) (ctrl u) (ctrl v) (lamp p) := by
  decide +kernel
set_option maxHeartbeats 18000000 in
theorem third : ∀ (u : Fin 3) (p q : Key), covers (two u p q) (ctrl u) (lamp p) (lamp q) := by
  decide +kernel
set_option maxHeartbeats 35000000 in
theorem fourth : ∀ (p q r : Key), covers (three p q r) (lamp p) (lamp q) (lamp r) := by
  decide +kernel

end
end KnotRoundTrip.Next.AnyTicket.Quartet
