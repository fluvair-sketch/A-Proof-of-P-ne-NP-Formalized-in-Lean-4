import Switchboard

/-! # The order test uses the same two addresses twice each

On an active pair, B changes the steering bit used by A. The two A
contacts then use different rectangles. Both B operations cancel and
the remaining mask has four off-port entries. All D readings survive.
-/
namespace OrderTest
open MagicGrid Rectangle TwinSheet Contact Switchboard

def turn (P : Pairing) := play P [A,B,A,B]

def active (P : Pairing) := showAt P A = true ∧ showAt P B = true

theorem AABB (P : Pairing) : play P [A,A,B,B] = P := by
  change step (step (step (step P A) A) B) B = P
  rw [involution,involution]

theorem a_effect (P : Pairing) :
    hidden (step P A) = (hidden P ^^ (showAt P A && steering P)) := by
  have e : val (mask (address P A)) C = steering P := by
    unfold address; cases h : steering P <;> simp only [Bool.false_eq_true,eq_self,true_and,ite_true,ite_false] <;> rfl
  unfold Switchboard.hidden;rw [front,e]

theorem b_effect (P : Pairing) : hidden (step P B) = hidden P := by
  have e : val (mask (address P B)) C = false := by
    have r : address P B = B := by simp [address,show B ≠ A by decide]
    rw [r];rfl
  unfold Switchboard.hidden;rw [front,e];simp

/-- Difference of histories lies in physical X at cell (1,2), not an
externally updated bookkeeping bit. -/
theorem order (P : Pairing) :
    hidden (turn P) = (hidden P ^^ (showAt P A && showAt P B)) := by
  change hidden (step (step (step (step P A) B) A) B) = _
  rw [b_effect,a_effect,b_effect,a_effect,read_B,read_A]
  simp only [keep]
  exact (by decide : ∀ p a b k : Bool,
      ((p ^^ (a && k)) ^^ (a && (k ^^ b))) = (p ^^ (a && b))) _ _ _ _

theorem restored (P : Pairing) : steering (turn P) = steering P ∧ sheet (turn P) = sheet P := by
  change steering (step (step (step (step P A) B) A) B) = _ ∧
    sheet (step (step (step (step P A) B) A) B) = _
  simp only [read_A,read_B,anchor_step,keep]
  exact (by decide : ∀ s p a b : Bool,
    ((s ^^ b) ^^ b) = s ∧ ((((p ^^ a) ^^ b) ^^ a) ^^ b) = p) _ _ _ _

theorem different (P : Pairing) (on : active P) : turn P ≠ play P [A,A,B,B] := by
  intro eq
  have e := order P
  rw [eq,AABB,on.1,on.2] at e
  exact (by decide : ∀ p : Bool, p ≠ (p ^^ (true && true))) _ e

/-- The net off-port rectangle is independent of the initial steering bit. -/
def patch (f : Cell) := val (mask A) f ^^ val (mask C) f

theorem moves (P : Pairing) (f : Cell) : val (turn P).X f =
    (val P.X f ^^ ((showAt P A && showAt P B) && patch f)) := by
  have u (Q) : val (mask (address Q A)) f =
      (if steering Q then val (mask C) f else val (mask A) f) := by
    unfold address
    cases e : steering Q <;> simp
  have v (Q) : address Q B = B := by simp [address,show B ≠ A by decide]
  change val (step (step (step (step P A) B) A) B).X f = _
  simp only [front,u,v,read_A,read_B,keep,patch]
  have check : ∀ x a b k l r m : Bool,
      ((((x ^^ (a && (if k then r else l))) ^^ (b && m)) ^^
        (a && (if (k ^^ b) then r else l))) ^^ (b && m)) =
          (x ^^ ((a && b) && (l ^^ r))) := by decide
  exact check _ _ _ _ _ _ _

theorem all_readings (P : Pairing) (f : Cell) : showAt (turn P) f = showAt P f := old P _ f

theorem again (P : Pairing) : turn (turn P) = P := by
  have x : (turn (turn P)).X = P.X := by
    funext i j
    change val (turn (turn P)).X (i,j) = val P.X (i,j)
    rw [moves,moves,all_readings,all_readings];simp
  apply TwinSheet.ext x
  funext i j
  have e := (all_readings (turn P) (i,j)).trans (all_readings P (i,j))
  unfold showAt at e
  rw [x] at e
  exact (by decide : ∀ x a b : Bool, (x ^^ a) = (x ^^ b) → a=b) _ _ _ e
end OrderTest
