import AllStarts

/-! # Read a relation between two real histories and move a third

All coordinates hold legal paired tables. A macro has two orders, not
two supplied endpoint choices. The local contact relation from FixedFlip
verifies its unique successor. A port e may be fixed before the run from
the immutable joint table; e need not be the center for the page equation.
-/
namespace Calibrate
open MagicGrid Rectangle TwinSheet Geometry JointMove FourStroke TwoCopies

abbrev Vector (I : Type) := I → Bool
abbrev Bank (I : Type) := I → Pairing
structure Gate (I : Type) where
  dst : I
  left : I
  right : I
  dl : dst ≠ left
  dr : dst ≠ right
  lr : left ≠ right

variable {I : Type} [DecidableEq I]

def read (p : Vector I) (j k : I) := p j ^^ p k

def select (p : Vector I) (g : Gate I) := !(read p g.left g.right)

def step (p : Vector I) (g : Gate I) : Vector I := fun i =>
  if i=g.dst then p i ^^ select p g else p i

def play (p : Vector I) (w : List (Gate I)) := w.foldl step p

def pages (z : Bank I) : Vector I := fun i => FourStroke.bit (z i)

def orders (e : Cell) (p : Vector I) (g : Gate I) :=
  if select p g then block e else flat e

def physical (e : Cell) (z : Bank I) (g : Gate I) : Bank I := fun i =>
  if i=g.dst then walk (z i) (orders e (pages z) g) else z i

def path (e : Cell) (z : Bank I) (w : List (Gate I)) := w.foldl (physical e) z

def ready (e : Cell) (z : Bank I) := ∀ i, showAt (z i) e=true

omit [DecidableEq I] in
theorem same_cost (e : Cell) (p : Vector I) (g : Gate I) :
    (orders e p g).length = 4 ∧ (orders e p g).Perm (flat e) := by
  unfold orders; split
  · exact ⟨rfl,List.Perm.cons _ (List.Perm.swap _ _ _)⟩
  · exact ⟨rfl,List.Perm.refl _⟩

omit [DecidableEq I] in
theorem contact (e : Cell) (z : Bank I) (g : Gate I) :
    ∃! Q, FixedEndpoint.Checked (z g.dst) (orders e (pages z) g) Q := by
  simp only [FixedEndpoint.relational]; exact ⟨_,rfl,fun _ h => h⟩

theorem keep (e : Cell) (z : Bank I) (g : Gate I) (i : I) (f : Cell) :
    showAt (physical e z g i) f = showAt (z i) f := by
  unfold physical;split
  · exact all_old _ _ _
  · rfl

theorem at_target (e : Cell) (z : Bank I) (g : Gate I) :
    physical e z g g.dst = walk (z g.dst) (orders e (pages z) g) := by simp [physical]

theorem step_pages {e : Cell} {z : Bank I} (h : ready e z) (g : Gate I) :
    pages (physical e z g) = step (pages z) g := by
  funext i
  by_cases a : i=g.dst
  · subst i
    change FourStroke.bit (physical e z g g.dst) = _
    rw [at_target,step,ite_eq_left rfl,orders]
    cases c : select (pages z) g
    · simp [flat_id,pages]
    · change FourStroke.bit (FourStroke.turn (z g.dst) e) = _
      rw [phase,h];rfl
  · simp [pages,physical,step,a]

theorem ready_step {e : Cell} {z : Bank I} (h : ready e z) (g : Gate I) :
    ready e (physical e z g) := fun i => (keep e z g i e).trans (h i)

theorem project {e : Cell} {z : Bank I} (h : ready e z) (w : List (Gate I)) :
    pages (path e z w) = play (pages z) w := by
  induction w generalizing z with
  | nil => rfl
  | cons g w ih =>
    change pages (path e (physical e z g) w) = play (step (pages z) g) w
    rw [ih (ready_step h g),step_pages h]

theorem guards (p : Vector I) (g : Gate I) : select (step p g) g = select p g := by
  simp [select,read,step,Ne.symm g.dl,Ne.symm g.dr]

theorem back (p : Vector I) (g : Gate I) : step (step p g) g = p := by
  funext i
  rw [step,guards]
  by_cases h : i=g.dst <;> simp [step,h]

theorem agree_others (e : Cell) (z : Bank I) (g : Gate I) :
    select (pages (physical e z g)) g = select (pages z) g := by
  simp [select,read,pages,physical,Ne.symm g.dl,Ne.symm g.dr]

theorem undo (e : Cell) (z : Bank I) (g : Gate I) : physical e (physical e z g) g = z := by
  have o : orders e (pages (physical e z g)) g = orders e (pages z) g := by
    rw [orders,agree_others];rfl
  funext i
  by_cases a : i=g.dst
  · subst i;rw [at_target,o,at_target,orders]
    split
    · exact FourStroke.involution _ _
    · rw [flat_id,flat_id]
  · simp [physical,a]

theorem rewind (e : Cell) (z : Bank I) (w : List (Gate I)) : path e (path e z w) w.reverse = z := by
  induction w generalizing z with
  | nil => rfl
  | cons g w ih =>
    rw [List.reverse_cons,path,List.foldl_append]
    change physical e (path e (path e (physical e z g) w) w.reverse) g = z
    rw [ih,undo]

omit [DecidableEq I] in
theorem telescopes (p : Vector I) (i j k : I) :
    (read p i j ^^ read p j k) = read p i k := by
  unfold read;exact (by decide : ∀ a b c : Bool, ((a ^^ b) ^^ (b ^^ c)) = (a ^^ c)) _ _ _

theorem available (P : Pairing) : ∃ e : Cell, showAt P e = true := by
  by_contra! h
  have zero : xor P.X P.Y = TwinSheet.zero := by
    funext i j
    exact Bool.eq_false_iff.mpr (h (i,j))
  have odd := whole P;rw [zero] at odd;exact Bool.false_ne_true odd
end Calibrate
