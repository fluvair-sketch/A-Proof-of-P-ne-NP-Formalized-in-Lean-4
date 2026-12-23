import Rectangle

/-! # Two actual banks, one fixed public input

The first bank satisfies the three rows; the second satisfies the three
columns. Only cross-bank differences are committed at a cell request.
The contact axiom of a transition is additional to the one-time SAT checks.
-/
namespace TwinSheet
open MagicGrid Rectangle

structure Pairing where
  X : Grid
  Y : Grid
  rows : tests false X
  cols : tests true Y

def xor (X Y : Grid) : Grid := fun i j => X i j ^^ Y i j
def zero : Grid := fun _ _ => false
def showAt (P : Pairing) (e : Cell) := val P.X e ^^ val P.Y e
def sheet (P : Pairing) := val P.X anchor

theorem pxor (X Y : Grid) (b : Bool) (i : Idx) :
    parity (see (xor X Y) (b,i)) = (parity (see X (b,i)) ^^ parity (see Y (b,i))) := by
  have l : ∀ a b c d e f : Bool,
      (((a ^^ d) ^^ (b ^^ e)) ^^ (c ^^ f)) = (((a ^^ b) ^^ c) ^^ ((d ^^ e) ^^ f)) := by decide
  cases b
  · exact l (X i 0) (X i 1) (X i 2) (Y i 0) (Y i 1) (Y i 2)
  · exact l (X 0 i) (X 1 i) (X 2 i) (Y 0 i) (Y 1 i) (Y 2 i)

theorem whole (P : Pairing) : MagicGrid.move (xor P.X P.Y) = true := by
  have l : ∀ a b c d e f : Bool,
      (((a ^^ d) ^^ (b ^^ e)) ^^ (c ^^ f)) = (((a ^^ b) ^^ c) ^^ ((d ^^ e) ^^ f)) := by decide
  have add (X Y : Grid) : MagicGrid.move (xor X Y) = (MagicGrid.move X ^^ MagicGrid.move Y) := by
    unfold MagicGrid.move
    simp only [pxor]
    exact l _ _ _ _ _ _
  rw [add,reads P.rows,reads P.cols];rfl

theorem ext {P Q : Pairing} (x : P.X=Q.X) (y : P.Y=Q.Y) : P=Q := by
  cases P;cases Q;simp only at x y;subst_vars;rfl

theorem shift_tests {X Z : Grid} {b : Bool} (ok : tests b X) (hz : even Z) : tests b (xor X Z) := by
  intro i
  rw [MagicGrid.ok,pxor,hz,Bool.xor_false]
  exact ok i

def shift (P : Pairing) (Z : Grid) (h : even Z) : Pairing :=
  ⟨xor P.X Z,xor P.Y Z,shift_tests P.rows h,shift_tests P.cols h⟩

theorem act (P : Pairing) (Z : Grid) (h : even Z) (e : Cell) :
    val (shift P Z h).X e = (val P.X e ^^ val Z e) ∧
    val (shift P Z h).Y e = (val P.Y e ^^ val Z e) := ⟨rfl,rfl⟩

theorem stays (P : Pairing) (Z : Grid) (h : even Z) (e : Cell) :
    showAt (shift P Z h) e = showAt P e := by
  rw [showAt,showAt,(act _ _ _ _).1,(act _ _ _ _).2]
  exact (by decide : ∀ a b c : Bool, ((a ^^ c) ^^ (b ^^ c)) = (a ^^ b)) _ _ _

theorem twice (P : Pairing) (Z : Grid) (h : even Z) : shift (shift P Z h) Z h = P := by
  apply ext <;> funext i j <;> simp [shift,xor]

theorem swap (P : Pairing) (Z W : Grid) (h : even Z) (g : even W) :
    shift (shift P Z h) W g = shift (shift P W g) Z h := by
  have l : ∀ a b c : Bool, ((a ^^ b) ^^ c) = ((a ^^ c) ^^ b) := by decide
  apply ext <;> funext i j <;> exact l _ _ _

def locked (P Q : Pairing) := ∀ f, showAt P f = showAt Q f

theorem same_change {P Q : Pairing} (h : locked P Q) : xor P.X Q.X = xor P.Y Q.Y := by
  funext i j
  exact (by decide : ∀ a b c d : Bool, (a ^^ b) = (c ^^ d) → (a ^^ c) = (b ^^ d))
    _ _ _ _ (h (i,j))

theorem cycle {P Q : Pairing} (h : locked P Q) : even (xor P.X Q.X) := by
  intro b i
  cases b
  · rw [pxor,P.rows i,Q.rows i,Bool.xor_self]
  · rw [same_change h,pxor,P.cols i,Q.cols i,Bool.xor_self]

theorem cert {P Q : Pairing} (h : locked P Q) : shift P (xor P.X Q.X) (cycle h) = Q := by
  apply ext
  · funext i j;simp [shift,xor]
  · change xor P.Y (xor P.X Q.X) = Q.Y
    rw [same_change h];funext i j;simp [xor]

/-- It is impossible to read two unequal raw ports, freeze their values,
and also require them to be joined by identity on the very same record. -/
theorem pin {P Q : Pairing} {e : Cell} (eq : val P.X e = val Q.Y e)
    (freeze : val P.Y e = val Q.Y e) : showAt P e = false := by
  rw [showAt,eq,freeze,Bool.xor_self]
end TwinSheet
