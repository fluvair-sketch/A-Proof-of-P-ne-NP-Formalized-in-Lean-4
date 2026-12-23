import JointMove

/-! # Same address, same multiset of modes, different histories

The A contact is steered by an actual bit in the old word. The B contact
changes precisely that control on a mismatch. Four steps return both
contact ports and the control to their old values. Every successful
commutator leaves a nonzero four-cell patch away from those ports.
-/
namespace FourStroke
open MagicGrid Rectangle TwinSheet JointMove Geometry

def A (P : Pairing) (e : Cell) := JointMove.move P (e,false)
def B (P : Pairing) (e : Cell) := JointMove.move P (e,true)

def block (e : Cell) : List Command := [(e,false),(e,true),(e,false),(e,true)]
def flat (e : Cell) : List Command := [(e,false),(e,false),(e,true),(e,true)]
def turn (P : Pairing) (e : Cell) := walk P (block e)
def bit (P : Pairing) := diag P.X

theorem flat_id (P : Pairing) (e : Cell) : walk P (flat e) = P := by
  change B (B (A (A P e) e) e) e = P
  unfold A B;rw [inverse,inverse]

theorem reveal (P : Pairing) (e f : Cell) : showAt (turn P e) f = showAt P f :=
  all_old _ _ _

theorem image (P : Pairing) (e f : Cell) :
    val (turn P e).X f = (val P.X f ^^ (showAt P e && val (patch e) f)) := by
  change val (B (A (B (A P e) e) e) e).X f = _
  unfold B A
  have a (Q) : key (JointMove.move Q (e,false)) e = key Q e := by simp [steering]
  have b (Q) : key (JointMove.move Q (e,true)) e = (key Q e ^^ showAt Q e) := by simp [steering]
  have rb (Q : Pairing) : val (region Q (e,true)) f = val (rect e true false) f := rfl
  have ra (Q : Pairing) : val (region Q (e,false)) f = val (rect e false (key Q e)) f := rfl
  simp only [front,ra,rb,keep,a,b]
  cases d : showAt P e
  · simp
  · simp only [Bool.true_and,Bool.xor_true,← combine e (key P e) f]
    exact (by decide : ∀ x u v z : Bool, ((((x ^^ u) ^^ z) ^^ v) ^^ z) = (x ^^ (u ^^ v))) _ _ _ _

theorem full {P : Pairing} {e : Cell} (h : showAt P e = true) :
    turn P e = shift P (patch e) (allowed e) := by
  have eq : (turn P e).X = (shift P (patch e) (allowed e)).X := by
    funext i j
    change val (turn P e).X (i,j) = _
    rw [image,h,Bool.true_and];rfl
  apply TwinSheet.ext eq
  funext i j
  have z := (reveal P e (i,j)).trans (stays P (patch e) (allowed e) (i,j)).symm
  unfold showAt at z;rw [eq] at z
  exact (by decide : ∀ p q r : Bool, (p ^^ q) = (p ^^ r) → q=r) _ _ _ z

theorem idle {P : Pairing} {e : Cell} (h : showAt P e = false) : turn P e = P := by
  have f (b : Bool) : JointMove.move P (e,b) = P := by simp [JointMove.move,h]
  change B (A (B (A P e) e) e) e = P
  unfold B A;rw [f,f,f,f]

theorem shiftbit (P : Pairing) (e : Cell) : bit (shift P (patch e) (allowed e)) = !(bit P) := by
  have add : ∀ a b c d x y : Bool, (((a ^^ d) ^^ (b ^^ x)) ^^ (c ^^ y)) =
    (((a ^^ b) ^^ c) ^^ ((d ^^ x) ^^ y)) := by decide
  have h : bit (shift P (patch e) (allowed e)) = (bit P ^^ diag (patch e)) :=
    add (P.X 0 0) (P.X 1 1) (P.X 2 2) _ _ _
  rw [h,odd];simp

theorem phase (P : Pairing) (e : Cell) : bit (turn P e) = (bit P ^^ showAt P e) := by
  cases h : showAt P e
  · rw [idle h];simp
  · rw [full h,shiftbit];simp

theorem order_iff (P : Pairing) (e : Cell) :
    turn P e ≠ walk P (flat e) ↔ showAt P e = true := by
  rw [flat_id]
  constructor
  · intro h;exact Bool.eq_true_of_not_eq_false fun f => h (idle f)
  · intro h eq
    have bad := phase P e
    rw [eq,h] at bad
    exact (by decide : ∀ b : Bool, b ≠ (b ^^ true)) _ bad

theorem involution (P : Pairing) (e : Cell) : turn (turn P e) e = P := by
  cases h : showAt P e
  · rw [idle h,idle h]
  · have g := (reveal P e e).trans h
    rw [full g,full h,twice]

def round (P : Pairing) (w : List Cell) := w.foldl turn P

theorem pass (P : Pairing) (w : List Cell) :
    bit (round P w) = (bit P ^^ Switchboard.tally P w) := by
  induction w generalizing P with
  | nil => simp [round,Switchboard.tally]
  | cons e w ih =>
    change bit (round (turn P e) w) = _
    have eq : showAt (turn P e) = showAt P := funext (reveal _ _)
    rw [ih,phase]
    simp only [Switchboard.tally,eq,List.map_cons,List.foldr_cons,Bool.xor_assoc]

theorem sweep (P : Pairing) {w : List Cell} (cover : w.Perm Switchboard.allCells) :
    bit (round P w) = !(bit P) := by
  have e := Switchboard.visit_all P cover
  rw [Switchboard.transport] at e
  rw [pass]
  exact (by decide : ∀ s t b : Bool, (s ^^ t) = !s → (b ^^ t) = !b) _ _ _ e
end FourStroke
