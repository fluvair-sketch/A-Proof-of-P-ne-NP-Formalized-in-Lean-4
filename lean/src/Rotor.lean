import Relative

/-! # A second address selected by the relative page

Two distinct contacts have exactly the same off-port patch. The first
route starts with A at (1,1); the other starts with B at (2,1). Both
addresses and both mode words are fixed before the run. The scheduler
chooses from the pair of real witnesses only, without a round counter.
-/
namespace Rotor
open MagicGrid Rectangle TwinSheet Geometry JointMove FourStroke TwoCopies Relative

def lower : Cell := (2,1)
def enabled (P : Pairing) := showAt P center = true ∧ showAt P lower = true

def choose (z : State) := if angle z then lower else center
def route (z : State) := if angle z then (block lower).reverse else block center
def lap (z : State) := applyWord z (route z)

theorem different : center ≠ lower := by decide

theorem low_patch : patch lower = patch center := by
  funext i j
  exact (by decide : ∀ i j : Idx, patch lower i j = patch center i j) i j

theorem low_turn {P : Pairing} (h : showAt P lower = true) :
    walk P (block lower) = mate P := by
  have e := FourStroke.full h
  exact e

theorem backwards {P : Pairing} (h : showAt P lower = true) :
    walk P (block lower).reverse = mate P := by
  have g : showAt (mate P) lower = true := (stays _ _ _ _).trans h
  have e := rewind (mate P) (block lower)
  rw [low_turn g,TwoCopies.twice] at e
  exact e

theorem effect {z : State} (on : enabled z.2) : lap z = (z.1,mate z.2) := by
  unfold lap route
  split
  · exact Prod.ext rfl (backwards on.2)
  · exact Prod.ext rfl (MemoryBit.opposite on.1).1

theorem ready {z : State} (on : enabled z.2) : enabled (lap z).2 := by
  rw [effect on]
  exact ⟨(stays z.2 cut (allowed center) center).trans on.1,
    (stays z.2 cut (allowed center) lower).trans on.2⟩

theorem changes {z : State} (on : enabled z.2) :
    display (lap z) = display z ∧ angle (lap z) = !angle z := by
  rw [effect on]
  refine ⟨Prod.ext rfl (snapshot _),?_⟩
  change (bit z.1 ^^ bit (mate z.2)) = _
  rw [toggle]
  exact (by decide : ∀ a b : Bool, (a ^^ !b) = !(a ^^ b)) _ _

theorem feedback {z : State} (on : enabled z.2) : choose (lap z) ≠ choose z := by
  rw [choose,choose,(changes on).2]
  cases angle z <;> decide

theorem cycle {z : State} (on : enabled z.2) : lap (lap z) = z := by
  rw [effect (ready on),effect on]
  exact Prod.ext rfl (TwoCopies.twice _)

theorem forced_next {z : State} (on : enabled z.2) :
    let afterOne (y : State) := advance y (choose y,angle y)
    display (afterOne (lap z)) ≠ display (afterOne z) := by
  have h := changes on
  dsimp only
  intro eq
  have cross : view (JointMove.move (lap z).2 (choose (lap z),angle (lap z))) =
      view (JointMove.move z.2 (choose z,angle z)) := congrArg Prod.snd eq
  have old (t : State) (ok : enabled t.2) :
      (view (JointMove.move t.2 (choose t,angle t))).2 (control center) =
      (key t.2 center ^^ angle t) := by
    rw [MemoryBit.known]
    cases e : angle t
    · rw [choose,e,ite_eq_right (by decide),steering,ok.1]
      rfl
    · rw [choose,e,ite_eq_left rfl]
      change key (JointMove.move t.2 (lower,true)) lower = (key t.2 lower ^^ true)
      rw [steering,ok.2];rfl
  have now := congrArg (fun v : Screen => v.2 (control center)) cross
  rw [old _ (ready on),old _ on,h.2,effect on] at now
  simp only [key_eq] at now
  exact (by decide : ∀ a b : Bool, (a ^^ !b) ≠ (a ^^ b)) _ _ now

def seed : Pairing where
  X _ _ := false
  Y i j := match i.val with
    | 0 => false
    | 1 => decide (j=1)
    | _ => decide (j≠0)
  rows := by intro i;rfl
  cols := by unfold tests;decide

theorem nonempty : enabled seed := ⟨rfl,rfl⟩
end Rotor
