import TwinSheet

/-! # Two families of rectangles and their difference patch -/

namespace Geometry
open MagicGrid Rectangle TwinSheet

/-- The least index absent from both coordinates. -/
def third (e : Cell) : Idx :=
  if e.1 ≠ 0 ∧ e.2 ≠ 0 then 0
  else if e.1 ≠ 1 ∧ e.2 ≠ 1 then 1
  else 2

/-- The remaining column after the original column and `third e`. -/
def spare (e : Cell) : Idx := third (e.2, third e)

def control (e : Cell) : Cell := (third e, 1)

/-- Select the pair `x, y` in pair mode, and all indices except `y` otherwise. -/
private def stripe (x y : Idx) (pair : Bool) (i : Idx) : Bool :=
  if pair then decide (i = x ∨ i = y) else decide (i ≠ y)

private def otherColumn (e : Cell) (b k : Bool) : Idx :=
  if b then (if e.2 = 1 then third e else 1)
  else if k then spare e else third e

/-- Family A omits the control row; family B includes it and uses column 1. -/
def rect (e : Cell) (b k : Bool) : Grid := fun i j =>
  stripe e.1 (third e) b i && stripe e.2 (otherColumn e b k) true j

def patch (e : Cell) : Grid := fun i j =>
  decide (i ≠ third e) && decide (j ≠ e.2)

def center : Cell := (1, 1)

def diag (X : Grid) := (X 0 0 ^^ X 1 1) ^^ X 2 2

set_option maxHeartbeats 2000000 in
theorem legal (e : Cell) (b k : Bool) : even (rect e b k) := by
  obtain ⟨i, j⟩ := e
  exact (by decide : ∀ x y : Idx, ∀ a c d : Bool, ∀ r : Idx,
    parity (see (rect (x, y) a c) (d, r)) = false) i j b k

theorem touches (e : Cell) (b k : Bool) : val (rect e b k) e = true := by
  obtain ⟨i, j⟩ := e
  exact (by decide : ∀ x y : Idx, ∀ a c : Bool,
    val (rect (x, y) a c) (x, y) = true) i j b k

theorem turn (e : Cell) (b k : Bool) : val (rect e b k) (control e) = b := by
  obtain ⟨i, j⟩ := e
  exact (by decide : ∀ x y : Idx, ∀ a c : Bool,
    val (rect (x, y) a c) (control (x, y)) = a) i j b k

theorem fixedB (e : Cell) (k : Bool) : rect e true k = rect e true false := by
  rfl

set_option maxHeartbeats 2000000 in
theorem combine (e : Cell) (k : Bool) (f : Cell) :
    (val (rect e false k) f ^^ val (rect e false (!k)) f) = val (patch e) f := by
  obtain ⟨i, j⟩ := e
  obtain ⟨r, s⟩ := f
  exact (by decide : ∀ x y : Idx, ∀ a : Bool, ∀ u v : Idx,
    (val (rect (x, y) false a) (u, v) ^^ val (rect (x, y) false (!a)) (u, v)) =
      val (patch (x, y)) (u, v)) i j k r s

theorem odd (e : Cell) : diag (patch e) = true := by
  obtain ⟨i, j⟩ := e
  exact (by decide : ∀ x y : Idx, diag (patch (x, y)) = true) i j

theorem zero_column (i : Idx) : patch center i 1 = false := by
  exact (by decide : ∀ x : Idx, patch center x 1 = false) i

theorem allowed (e : Cell) : even (patch e) := by
  obtain ⟨i, j⟩ := e
  exact (by decide : ∀ x y : Idx, ∀ b : Bool, ∀ r : Idx,
    parity (see (patch (x, y)) (b, r)) = false) i j

private def bits (a b c : Bool) : Triple := fun i =>
  if i = 0 then a else if i = 1 then b else c

private theorem bits_eq (t : Triple) : bits (t 0) (t 1) (t 2) = t := by
  funext i
  have h := (by decide : ∀ j : Idx, j = 0 ∨ j = 1 ∨ j = 2) i
  rcases h with rfl | rfl | rfl <;> rfl

set_option maxHeartbeats 2000000 in
/-- An even line supported on a stripe is determined by one selected entry. -/
private theorem copyLine (x y : Idx) (p : Bool) (hx : stripe x y p x = true)
    (t : Triple) (ok : parity t = false)
    (off : ∀ i, stripe x y p i = false → t i = false) (j : Idx) :
    t j = (t x && stripe x y p j) := by
  have h : ∀ u v w : Idx, ∀ q a b c : Bool,
      stripe u v q u = true → parity (bits a b c) = false →
      (∀ i, stripe u v q i = false → bits a b c i = false) →
      bits a b c w = (bits a b c u && stripe u v q w) := by decide
  have line := h x y j p (t 0) (t 1) (t 2)
  rw [bits_eq t] at line
  exact line hx ok off

/-- Copy along the target row, then along the column through `e`. -/
theorem rigid (e : Cell) (b k : Bool) (Z : Grid) (ok : even Z)
    (off : ∀ f, val (rect e b k) f = false → val Z f = false) :
    ∀ f, val Z f = (val Z e && val (rect e b k) f) := by
  let c := otherColumn e b k
  have both : ∀ x y : Bool, (x && y) = true → x = true ∧ y = true := by decide
  have onCell := both (stripe e.1 (third e) b e.1) (stripe e.2 c true e.2)
    (touches e b k)
  rintro ⟨r, s⟩
  have row : Z r s = (Z r e.2 && stripe e.2 c true s) := by
    refine copyLine e.2 c true onCell.2 (Z r) (ok false r) ?_ s
    intro i hi
    exact off (r, i) (by
      change (stripe e.1 (third e) b r && stripe e.2 c true i) = false
      simp [hi])
  have col : Z r e.2 = (Z e.1 e.2 && stripe e.1 (third e) b r) := by
    refine copyLine e.1 (third e) b onCell.1 (fun i => Z i e.2) (ok true e.2) ?_ r
    intro i hi
    exact off (i, e.2) (by
      change (stripe e.1 (third e) b i && stripe e.2 c true e.2) = false
      simp [hi])
  change Z r s = (Z e.1 e.2 && (stripe e.1 (third e) b r && stripe e.2 c true s))
  rw [row, col, Bool.and_assoc]

end Geometry
