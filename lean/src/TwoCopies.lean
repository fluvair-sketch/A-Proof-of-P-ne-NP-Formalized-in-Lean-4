import FourStroke

/-! # Two legal lifts of each visible state

The screen may show all nine immutable differences and both banks on the
entire top row and middle column. Only four cells per bank remain hidden.
The screen determines the next screen for each of the eighteen commands.
The remaining bit is real, lives in the witness and changes under transport.
-/
namespace TwoCopies
open MagicGrid Rectangle TwinSheet JointMove Geometry FourStroke

abbrev cut := patch center
def mate (P : Pairing) := shift P cut (allowed center)

abbrev Screen := (Cell → Bool) × (Cell → Bool)

def view (P : Pairing) : Screen :=
  (showAt P,fun e => if val cut e then false else val P.X e)

theorem twice (P : Pairing) : mate (mate P) = P := TwinSheet.twice P cut _
theorem toggle (P : Pairing) : bit (mate P) = !bit P := shiftbit _ _

theorem free (P : Pairing) : mate P ≠ P := by
  intro eq
  have bad := toggle P
  rw [eq] at bad
  exact (by decide : ∀ b : Bool, b ≠ !b) _ bad

theorem snapshot (P : Pairing) : view (mate P) = view P := by
  refine Prod.ext (funext (stays P cut (allowed center))) ?_
  funext e
  change (if val cut e then false else val (mate P).X e) =
    (if val cut e then false else val P.X e)
  cases c : val cut e
  · rw [mate,(act _ _ _ e).1,c];simp
  · rfl

theorem crossed {P Q : Pairing} (eq : view P = view Q) {f : Cell} (c : val cut f = false) :
    val P.X f = val Q.X f ∧ val P.Y f = val Q.Y f := by
  have x := congrFun (congrArg Prod.snd eq) f
  simp only [view,c,Bool.false_eq_true,ite_false] at x
  have y : showAt P f = showAt Q f := congrFun (congrArg Prod.fst eq) f
  unfold showAt at y;rw [x] at y
  exact ⟨x,(by decide : ∀ a b c : Bool, (a ^^ b) = (a ^^ c) → b=c) _ _ _ y⟩

theorem as_rectangle : cut = rect (1,2) false false := by
  funext i j
  exact (by decide : ∀ i j : Idx, cut i j = rect (1,2) false false i j) i j

theorem fiber {P Q : Pairing} : view P = view Q ↔ Q=P ∨ Q=mate P := by
  constructor
  · intro h
    have eq : locked P Q := fun f => congrFun (congrArg Prod.fst h) f
    have off (f) (a : val cut f = false) : val (xor P.X Q.X) f = false := by
      change (val P.X f ^^ val Q.X f) = false
      rw [(crossed h a).1,Bool.xor_self]
    rw [as_rectangle] at off
    have d := Geometry.rigid (1,2) false false _ (cycle eq) off
    rw [← as_rectangle] at d
    have same (W : Pairing) (both : locked P W) (first : Q.X = W.X) : Q=W := by
      apply TwinSheet.ext first
      funext i j
      have test := (eq (i,j)).symm.trans (both (i,j))
      unfold showAt at test;rw [first] at test
      exact (by decide : ∀ a b c : Bool, (a ^^ b) = (a ^^ c) → b=c) _ _ _ test
    cases l : val (xor P.X Q.X) (1,2)
    · left; apply same P (fun _ => rfl)
      funext i j
      have f := d (i,j)
      rw [l,Bool.false_and] at f
      exact (by decide : ∀ a b : Bool, (a ^^ b) = false → b=a) _ _ f
    · right; apply same (mate P) (fun f => (stays P cut _ f).symm)
      funext i j
      have f := d (i,j)
      rw [l,Bool.true_and] at f
      exact (by decide : ∀ a b c : Bool, (a ^^ b) = c → b=(a ^^ c))
        (P.X i j) (Q.X i j) (cut i j) f
  · rintro (rfl|rfl)
    · rfl
    · exact (snapshot _).symm

theorem key_eq (P : Pairing) (e : Cell) : key (mate P) e = key P e := by
  exact (crossed (snapshot P) (f:=control e) (zero_column (third e))).1

theorem commute (P : Pairing) (a : Command) :
    JointMove.move (mate P) a = mate (JointMove.move P a) := by
  have same : region (mate P) a = region P a := by rw [region,region,key_eq]
  have joint : showAt (mate P) a.1 = showAt P a.1 := stays _ _ _ _
  have x : (JointMove.move (mate P) a).X = (mate (JointMove.move P a)).X := by
    funext i j
    change val (JointMove.move (mate P) a).X (i,j) = val (mate (JointMove.move P a)).X (i,j)
    rw [front,same,joint]
    change ((val P.X (i,j) ^^ val cut (i,j)) ^^ _) =
      (val (JointMove.move P a).X (i,j) ^^ val cut (i,j))
    rw [front]
    exact (by decide : ∀ u v w : Bool, ((u ^^ v) ^^ w) = ((u ^^ w) ^^ v)) _ _ _
  apply TwinSheet.ext x
  funext i j
  have g : showAt (JointMove.move (mate P) a) (i,j) = showAt (mate (JointMove.move P a)) (i,j) := by
    rw [keep,mate,mate,stays,stays,keep]
  unfold showAt at g;rw [x] at g
  exact (by decide : ∀ a b c : Bool, (a ^^ b) = (a ^^ c) → b=c) _ _ _ g

theorem exact_state {P Q : Pairing} (h : view P = view Q) (b : bit P = bit Q) : P=Q := by
  rcases fiber.mp h with rfl|rfl
  · rfl
  · rw [toggle] at b
    exact ((by decide : ∀ a : Bool, a ≠ !a) _ b).elim
end TwoCopies
