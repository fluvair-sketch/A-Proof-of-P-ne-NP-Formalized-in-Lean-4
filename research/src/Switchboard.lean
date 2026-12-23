import Contact

/-! # One fixed local rule and a reversible history

A request is a coordinate in a fixed board, not a switch to another SAT
input. The address A can use the old bit at B to determine its footprint.
Both footprints contain A and the common transport reference. Neither
modifies B during that read. No new free choices are made after publication.
-/
namespace Switchboard
open MagicGrid Rectangle TwinSheet Contact

def A : Cell := (1,0)
def B : Cell := (2,1)
def C : Cell := (1,2)
def steering (P : Pairing) := val P.X B
def hidden (P : Pairing) := val P.X C

def address (P : Pairing) (e : Cell) : Cell :=
  if e=A ∧ steering P=true then C else e

def step (P : Pairing) (e : Cell) := result P e (address P e)

theorem inside (P : Pairing) (e : Cell) : val (mask (address P e)) e = true := by
  unfold address
  split
  next h => rw [h.1];rfl
  next => exact contains e

theorem following (P : Pairing) (e : Cell) :
    ∀ Q, joins P Q e (address P e) ↔ Q = step P e := by
  intro Q
  exact ⟨Contact.unique (inside P e),by rintro rfl;exact Contact.valid P (inside P e)⟩

theorem keep (P : Pairing) (e f : Cell) : showAt (step P e) f = showAt P f := kept _ _ _ _

theorem anchor_step (P : Pairing) (e : Cell) :
    sheet (step P e) = (sheet P ^^ showAt P e) := page _ _ _

theorem front (P : Pairing) (e f : Cell) :
    val (step P e).X f = (val P.X f ^^ (showAt P e && val (mask (address P e)) f)) :=
  (delta _ _ _ _).1

theorem read_A (P : Pairing) : steering (step P A) = steering P := by
  have off : val (mask (address P A)) B = false := by unfold address;split <;> rfl
  unfold steering
  rw [front,off];simp

theorem read_B (P : Pairing) : steering (step P B) = (steering P ^^ showAt P B) := by
  unfold steering
  rw [front,inside,Bool.and_true]

theorem no_reselect (P : Pairing) (e : Cell) : address (step P e) e = address P e := by
  by_cases eq : e=A
  · subst e;unfold address;rw [read_A]
  · simp [address,eq]

theorem involution (P : Pairing) (e : Cell) : step (step P e) e = P := by
  change result (step P e) e (address (step P e) e) = P
  rw [no_reselect]
  exact Contact.reverse _ _ _

def play (P : Pairing) (w : List Cell) := w.foldl step P

theorem append (P : Pairing) (u v : List Cell) : play P (u++v) = play (play P u) v :=
  List.foldl_append

theorem replay (P : Pairing) (w : List Cell) : play (play P w) w.reverse = P := by
  induction w generalizing P with
  | nil => rfl
  | cons e w ih =>
    rw [List.reverse_cons,append]
    change step (play (play (step P e) w) w.reverse) e = P
    rw [ih,involution]

theorem old (P : Pairing) (w : List Cell) (f : Cell) : showAt (play P w) f = showAt P f := by
  induction w generalizing P with
  | nil => rfl
  | cons e w ih => exact (ih (step P e)).trans (keep _ _ _)

def tally (P : Pairing) (w : List Cell) := (w.map (showAt P)).foldr (· ^^ ·) false

theorem transport (P : Pairing) (w : List Cell) : sheet (play P w) = (sheet P ^^ tally P w) := by
  induction w generalizing P with
  | nil => simp [play,tally]
  | cons e w ih =>
    change sheet (play (step P e) w) = _
    have eq : showAt (step P e) = showAt P := funext (keep _ _)
    rw [ih,anchor_step]
    simp only [tally,eq,List.map_cons,List.foldr_cons,Bool.xor_assoc]

def allCells : List Cell := [(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(2,0),(2,1),(2,2)]

theorem odd (P : Pairing) : tally P allCells = true := by
  have e := whole P
  change (((showAt P (0,0) ^^ showAt P (0,1) ^^ showAt P (0,2)) ^^
    (showAt P (1,0) ^^ showAt P (1,1) ^^ showAt P (1,2))) ^^
    (showAt P (2,0) ^^ showAt P (2,1) ^^ showAt P (2,2))) = true at e
  simpa only [tally,allCells,List.map_cons,List.foldr_cons,List.map_nil,List.foldr_nil,
    Bool.xor_false,Bool.xor_assoc] using e

theorem visit_all (P : Pairing) {w : List Cell} (cover : w.Perm allCells) :
    sheet (play P w) = !(sheet P) := by
  have stable (a b : List Cell) (perm : a.Perm b) : tally P a = tally P b := by
    induction perm with
    | nil => rfl
    | cons x _ ih =>
      change (showAt P x ^^ _) = (showAt P x ^^ _)
      exact congrArg (showAt P x ^^ ·) ih
    | swap x y l =>
      exact (by decide : ∀ a b c : Bool, (a ^^ (b ^^ c)) = (b ^^ (a ^^ c))) _ _ (tally P l)
    | trans _ _ ih jh => exact ih.trans jh
  rw [transport,stable _ _ cover,odd];simp
end Switchboard
