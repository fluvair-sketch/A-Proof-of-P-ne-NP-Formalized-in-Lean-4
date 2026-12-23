import FixedEndpoint

/-! # Closed feedback for every legal initial pair

No availability test for a particular cell is needed. Each block consumes
one unused cell and a relative measurement; its mode order may be reversed.
The full permutation may be chosen online. The first address of the next
sweep is forced to differ and two complete sweeps restore the record.
-/
namespace AllStarts
open Rectangle TwinSheet Geometry JointMove FourStroke TwoCopies Relative

/-- Both mode orders implement the same endpoint map, since a four-stroke
commutator has order dividing two in this model. -/
theorem reverse_block (P : Pairing) (e : Cell) :
    walk P (block e).reverse = FourStroke.turn P e := by
  have h := rewind (FourStroke.turn P e) (block e)
  change walk (FourStroke.turn (FourStroke.turn P e) e) (block e).reverse = _ at h
  rw [FourStroke.involution] at h
  exact h

def order (z : State) (e : Cell) := if angle z then (block e).reverse else block e

def stroke (z : State) (e : Cell) := applyWord z (order z e)

theorem update (z : State) (e : Cell) : stroke z e = (z.1,FourStroke.turn z.2 e) := by
  unfold stroke applyWord order
  split
  · rw [reverse_block]
  · rfl

theorem gate (z : State) (e : Cell) : angle (stroke z e) = (angle z ^^ showAt z.2 e) := by
  rw [update];simp only [angle,phase,Bool.xor_assoc]

/-- Given the set of cells still pending in a sweep, the scheduler may
use all its memory. Its only duty here is to visit each cell once. -/
def run (z : State) (w : List Cell) := w.foldl stroke z

theorem normal (z : State) (w : List Cell) : run z w = (z.1,FourStroke.round z.2 w) := by
  induction w generalizing z with
  | nil => rfl
  | cons e w ih =>
    change run (stroke z e) w = _
    rw [ih,update];rfl

theorem flips (z : State) {w} (ok : List.Perm w Switchboard.allCells) :
    angle (run z w) = !angle z := by
  rw [normal];simp only [angle,FourStroke.sweep _ ok]
  exact (by decide : ∀ a b : Bool, (a ^^ !b) = !(a ^^ b)) _ _

private theorem moves (P : Pairing) (e : Cell) (x : Cell) :
    val (FourStroke.turn P e).X x = (val P.X x ^^ (showAt P e && val (patch e) x)) := image P e x

theorem swap_cells (P : Pairing) (e f : Cell) :
    FourStroke.turn (FourStroke.turn P e) f = FourStroke.turn (FourStroke.turn P f) e := by
  have eq : (FourStroke.turn (FourStroke.turn P e) f).X =
      (FourStroke.turn (FourStroke.turn P f) e).X := by
    funext i j
    change val (FourStroke.turn (FourStroke.turn P e) f).X (i,j) =
      val (FourStroke.turn (FourStroke.turn P f) e).X (i,j)
    simp only [moves,reveal]
    exact (by decide : ∀ x a b : Bool, ((x ^^ a) ^^ b) = ((x ^^ b) ^^ a)) _ _ _
  apply TwinSheet.ext eq
  funext i j
  have same := ((reveal (FourStroke.turn P e) f (i,j)).trans (reveal P e (i,j))).trans
    ((reveal (FourStroke.turn P f) e (i,j)).trans (reveal P f (i,j))).symm
  unfold showAt at same;rw [eq] at same
  exact (by decide : ∀ x a b : Bool, (x ^^ a) = (x ^^ b) → a=b) _ _ _ same

theorem reorder {w v : List Cell} (ok : w.Perm v) (z : State) : run z w = run z v := by
  induction ok generalizing z with
  | nil => rfl
  | cons e _ ih => exact ih (stroke z e)
  | swap a b t =>
    have h : stroke (stroke z b) a = stroke (stroke z a) b := by
      simp only [update,swap_cells _ b a]
    exact congrArg (fun u => run u t) h
  | trans _ _ ih jh => exact (ih z).trans (jh z)

theorem undo (z : State) (w : List Cell) : run (run z w) w.reverse = z := by
  induction w generalizing z with
  | nil => rfl
  | cons e w ih =>
    change run (run (stroke z e) w) (e::w).reverse = z
    have endstep (r : State) (t : List Cell) : run r (t++[e]) = stroke (run r t) e := by
      unfold run;rw [List.foldl_append];rfl
    rw [List.reverse_cons,endstep,ih,update,update]
    exact Prod.ext rfl (FourStroke.involution z.2 e)

def head (z : State) : Cell := if angle z then (2,2) else (0,0)

theorem next_address (z : State) {w} (ok : List.Perm w Switchboard.allCells) :
    head (run z w) ≠ head z := by
  rw [head,head,flips z ok]
  cases angle z <;> decide

theorem return_two (z : State) {w v} (first : List.Perm w Switchboard.allCells)
    (second : List.Perm v Switchboard.allCells) : run (run z w) v = z := by
  have e : v.Perm w.reverse := (second.trans first.symm).trans (List.reverse_perm w).symm
  rw [reorder e,undo]
end AllStarts
