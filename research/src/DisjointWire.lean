import SensitivityExact

/-! The four coordinates are the two splitter wires for each
of two opposite clauses. The tag is read from these four wires
and the real data bits, without using any spare coordinate. -/
namespace KnotRoundTrip.Next.Shore.Apex.Single.Sensitivity.Paths
open Complexity Complexity.SAT BarrierRoundTrip
open scoped Classical
noncomputable section
variable {i j n k t : ℕ} {r h b d : Bool} {u v a : TotalAssignment} {ρ : ℕ → Bool}
  {R : Bits → Bits} {x y z : Bits}

abbrev Quad := Bool × Bool × Bool × Bool
def legal (x y : Bool) (v : Quad) : Bool :=
  (x || v.1) && (!v.1 || !y || v.2.1) &&
  (!x || v.2.2.1) && (!v.2.2.1 || y || v.2.2.2)
def read (early x y : Bool) (v : Quad) : Bool :=
  if early then v.2.1 || (x && y && !v.2.2.2)
  else if !y then v.2.1 && !v.2.2.1
  else if !x then !(v.2.2.1 && v.2.2.2) else !v.2.2.2

def good (early r x y : Bool) (v : Quad) :=
  legal x y v && (read early x y v == r)
def either (a b c : Bool) := (c==a) || (c==b)
def can (a b v : Quad) :=
  either a.1 b.1 v.1 && either a.2.1 b.2.1 v.2.1 &&
    either a.2.2.1 b.2.2.1 v.2.2.1 && either a.2.2.2 b.2.2.2 v.2.2.2
def box (e r x y : Bool) (u v : Quad) :=
  ∀ a : Quad, can u v a=true → good e r x y a=true

def beginAt (r : Bool) : Quad := (true,r,false,false)
def fill (r : Bool) : Quad := (true,r,false,true)
def hand (e r : Bool) : Quad := (true,r,e || !r,true)
def work (e r x y : Bool) : Quad :=
  if e then (!x,r,true,true) else (true,true,y || !r,!y || !r)
def cleared (e r : Bool) : Quad := (false,!e || r,true,!r)
def finish (r : Bool) : Quad := (false,false,true,!r)

theorem initial (e r : Bool) :
    box e r false false (beginAt r) (fill r) ∧
    box e r false false (fill r) (hand e r) ∧
    box e r false false (hand e r) (work e r false false) := by
  unfold box
  cases e <;> cases r <;> decide
theorem final (e r : Bool) :
    box e r true true (work e r true true) (cleared e r) ∧
    box e r true true (cleared e r) (finish r) := by
  unfold box
  cases e <;> cases r <;> decide

def after (e r x y x' y' : Bool) : Quad :=
  if e then (!x',r,true,true)
  else (true,true,y || !r,!y' || !r)
def possible (e x y x' y' : Bool) :=
  (!x || x') && (!y || y') && (if e then (!y || x) && (!y' || x') else
    (!x || y) && (!x' || y')) && ((x==x') || (y==y'))
theorem advancing (e r x y x' y' : Bool) (g : possible e x y x' y'=true) :
    good e r x' y' (work e r x y)=true ∧
    box e r x' y' (work e r x y) (after e r x y x' y') ∧
    box e r x' y' (after e r x y x' y') (work e r x' y') := by
  unfold box
  revert g
  cases e <;> cases r <;> cases x <;> cases y <;> cases x' <;> cases y' <;> decide

theorem regular (e r x y : Bool)
    (h : if e then (y=true → x=true) else (x=true → y=true)) :
    good e r x y (work e r x y)=true := by
  revert h
  cases e <;> cases r <;> cases x <;> cases y <;> decide

end
end KnotRoundTrip.Next.Shore.Apex.Single.Sensitivity.Paths
