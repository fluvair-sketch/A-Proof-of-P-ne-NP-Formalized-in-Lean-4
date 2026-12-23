import TwoCopies

/-! # A nontrivial return on a literally fixed screen

A choice of representative for each display exists. It is the stronger
requirement of commuting with every allowed transition that fails.
Record the page as one extra bit and the dynamics become deterministic.
-/
namespace MemoryBit
open MagicGrid Rectangle TwinSheet Geometry JointMove FourStroke TwoCopies

/-- The increment is computed from the screen and command alone. -/
def charge (v : Screen) (a : Command) : Bool :=
  v.1 a.1 && diag (rect a.1 a.2 (v.2 (control a.1)))

theorem known (P : Pairing) (e : Cell) : (view P).2 (control e) = key P e := by
  change (if patch center (third e) 1 then false else val P.X (control e)) = _
  rw [zero_column];rfl

theorem update (P : Pairing) (a : Command) :
    bit (JointMove.move P a) = (bit P ^^ charge (view P) a) := by
  rw [charge,known]
  change bit (JointMove.move P a) = (bit P ^^ (showAt P a.1 && diag (region P a)))
  cases h : showAt P a.1
  · simp [JointMove.move,h]
  · rw [JointMove.move,ite_eq_left h,Bool.true_and]
    exact (by decide : ∀ a b c x y z : Bool,
      (((a ^^ x) ^^ (b ^^ y)) ^^ (c ^^ z)) = (((a ^^ b) ^^ c) ^^ ((x ^^ y) ^^ z)))
      (P.X 0 0) (P.X 1 1) (P.X 2 2) _ _ _

theorem projection {P Q : Pairing} (h : view P = view Q) (a : Command) :
    view (JointMove.move P a) = view (JointMove.move Q a) := by
  rcases fiber.mp h with rfl|rfl
  · rfl
  · rw [commute,snapshot]

theorem opposite {P : Pairing} (h : showAt P center = true) :
    walk P (block center) = mate P ∧
    view (walk P (block center)) = view (walk P (flat center)) ∧
    bit (walk P (block center)) ≠ bit (walk P (flat center)) := by
  have e : walk P (block center) = mate P := full h
  rw [e,flat_id,snapshot,toggle]
  exact ⟨rfl,rfl,(by decide : ∀ x : Bool, (!x) ≠ x) _⟩

def seed : Pairing where
  X _ _ := false
  Y i j := match i.val with
    | 0 => decide (j ≠ 2)
    | 1 => decide (j = 1)
    | _ => decide (j ≠ 1)
  rows := by intro i;rfl
  cols := by unfold tests;decide

theorem hit : showAt seed center = true := rfl

/-- Even if the rule is allowed to depend on the initial state and the
number of commands, returning the correct page after both orders is impossible
from the final screen alone. The orders themselves are NOT identical. -/
theorem memoryless {P : Pairing} (h : showAt P center = true) :
    ¬ ∃ d : Screen → Bool, ∀ w : List Command, w.length=4 →
      d (view (walk P w)) = bit (walk P w) := by
  rintro ⟨d,ok⟩
  have m := opposite h
  exact m.2.2 ((ok _ (show (block center).length=4 from rfl)).symm.trans
    ((congrArg d m.2.1).trans (ok _ rfl)))

/-- No section on the reachable screens is compatible with every move.
The decoder need not be computable. -/
theorem no_section : ¬ ∃ s : Screen → Pairing,
    (∀ P, view (s (view P)) = view P) ∧
    ∀ P a, s (view (JointMove.move P a)) = JointMove.move (s (view P)) a := by
  rintro ⟨s,lift,eq⟩
  have run (P : Pairing) (w : List Command) :
      s (view (walk P w)) = walk (s (view P)) w := by
    induction w generalizing P with
    | nil => rfl
    | cons a w ih =>
      change s (view (walk (JointMove.move P a) w)) = walk (JointMove.move (s (view P)) a) w
      rw [ih,eq]
  have h : showAt (s (view seed)) center = true :=
    (congrFun (congrArg Prod.fst (lift seed)) center).trans hit
  have e := run seed (block center)
  rw [(opposite hit).1,snapshot,(opposite h).1] at e
  exact free _ e.symm

/-- The amount of information is exact: the view plus the one page bit
identifies the entire state and admits the stated update law. -/
theorem sufficient : Function.Injective (fun P => (view P,bit P)) := by
  intro p q e
  exact exact_state (congrArg Prod.fst e) (congrArg Prod.snd e)
end MemoryBit
