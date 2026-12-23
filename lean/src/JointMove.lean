import Geometry
import OrderTest

/-! # The two same-cell joint operations

A and B are two different contacts with one fixed cell e. The transition
is characterized by its boundary agreement and the port equality. Its
input is a genuine paired record. Neither a page label nor a next record
is supplied to this operation.
-/
namespace JointMove
open Rectangle TwinSheet Geometry

abbrev Command := Cell × Bool

def key (P : Pairing) (e : Cell) := val P.X (control e)
def region (P : Pairing) (a : Command) := rect a.1 a.2 (key P a.1)

theorem inside (P : Pairing) (a : Command) : val (region P a) a.1 = true := touches _ _ _
theorem permitted (P : Pairing) (a : Command) : even (region P a) := legal _ _ _

def law (P : Pairing) (a : Command) (Q : Pairing) :=
  locked P Q ∧
  (∀ f, val (region P a) f = false → val P.X f = val Q.X f) ∧
  val P.X a.1 = val Q.Y a.1

def move (P : Pairing) (a : Command) : Pairing :=
  if showAt P a.1 then shift P (region P a) (permitted P a) else P

theorem front (P : Pairing) (a : Command) (f : Cell) :
    val (move P a).X f = (val P.X f ^^ (showAt P a.1 && val (region P a) f)) := by
  cases h : showAt P a.1
  · simp [move,h]
  · simpa [move,h] using (act P (region P a) (permitted P a) f).1

theorem keep (P : Pairing) (a : Command) (f : Cell) : showAt (move P a) f = showAt P f := by
  unfold move; split
  · exact stays _ _ _ _
  · rfl

theorem legal_next (P : Pairing) (a : Command) : law P a (move P a) := by
  refine ⟨fun f => (keep _ _ f).symm,?_,?_⟩
  · intro f off;rw [front,off];simp
  · have h := keep P a a.1
    unfold showAt at h
    have t := front P a a.1
    rw [inside,Bool.and_true,showAt] at t
    exact (by decide : ∀ i j k l : Bool, (k ^^ l)=(i ^^ j) → k=(i ^^ (i ^^ j)) → i=l) _ _ _ _ h t

theorem deterministic {P Q : Pairing} {a : Command} (h : law P a Q) : Q = move P a := by
  have eq := same_change h.1
  have d : val (xor P.X Q.X) a.1 = showAt P a.1 := by
    rw [eq]
    change (val P.Y a.1 ^^ val Q.Y a.1) = _
    rw [← h.2.2,showAt,Bool.xor_comm]
  have cut := Geometry.rigid a.1 a.2 (key P a.1) _ (cycle h.1) (by
    intro f off
    change (val P.X f ^^ val Q.X f) = false
    rw [h.2.1 f off,Bool.xor_self])
  have x : Q.X = (move P a).X := by
    funext i j
    have e := cut (i,j)
    rw [d] at e
    change val Q.X (i,j) = val (move P a).X (i,j)
    rw [front]
    exact (by decide : ∀ x y z : Bool, (x ^^ y)=z → y=(x ^^ z)) _ _ _ e
  apply TwinSheet.ext x
  funext i j
  have t := (h.1 (i,j)).symm.trans (keep P a (i,j)).symm
  unfold showAt at t
  rw [x] at t
  exact (by decide : ∀ p q r : Bool, (p ^^ q)=(p ^^ r) → q=r) _ _ _ t

theorem unique (P : Pairing) (a : Command) : ∃! Q, law P a Q :=
  ⟨_,legal_next _ _,fun _ h => deterministic h⟩

theorem steering (P : Pairing) (e : Cell) (b : Bool) :
    key (move P (e,b)) e = (key P e ^^ (showAt P e && b)) := by
  unfold key;rw [front]
  simp only [region,Geometry.turn]

theorem again_region (P : Pairing) (a : Command) : region (move P a) a = region P a := by
  rcases a with ⟨e,b⟩
  cases b
  · simp [region,steering]
  · change rect e true _ = rect e true _
    exact (fixedB _ _).trans (fixedB _ _).symm

theorem inverse (P : Pairing) (a : Command) : move (move P a) a = P := by
  have x : (move (move P a) a).X = P.X := by
    funext i j
    change val (move (move P a) a).X (i,j) = val P.X (i,j)
    rw [front,front,keep,again_region];simp
  apply TwinSheet.ext x
  funext i j
  have t := (keep (move P a) a (i,j)).trans (keep P a (i,j))
  unfold showAt at t;rw [x] at t
  exact (by decide : ∀ p q r : Bool, (p ^^ q)=(p ^^ r) → q=r) _ _ _ t

def walk (P : Pairing) (w : List Command) := w.foldl move P

theorem chain (P : Pairing) (s t : List Command) : walk P (s++t) = walk (walk P s) t :=
  List.foldl_append

theorem all_old (P : Pairing) (w : List Command) (e : Cell) : showAt (walk P w) e = showAt P e := by
  induction w generalizing P with
  | nil => rfl
  | cons a t ih => exact (ih (move P a)).trans (keep P a e)

theorem rewind (P : Pairing) (w : List Command) : walk (walk P w) w.reverse = P := by
  induction w generalizing P with
  | nil => rfl
  | cons a t ih =>
    rw [List.reverse_cons,chain]
    change move (walk (walk (move P a) t) t.reverse) a = P
    rw [ih,inverse]

/-- Re-read ANY earlier snapshot from the current word and the intervening
addresses. This is distinct from requiring every old raw bit to stay put. -/
theorem time_read {Y : Type} (read : Pairing → Y) (P : Pairing) (s t : List Command) :
    read (walk (walk P (s++t)) t.reverse) = read (walk P s) := by rw [chain,rewind]
end JointMove
