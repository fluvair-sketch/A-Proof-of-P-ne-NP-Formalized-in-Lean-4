import FlatEndpoint

/-! # Even grids supported on an anchored rectangle -/

namespace Rectangle
open MagicGrid

abbrev Cell := Idx × Idx

def val (X : Grid) (e : Cell) := X e.1 e.2

def anchor : Cell := (0, 0)

def far (i : Idx) : Idx := if i = 0 then 1 else i

def mask (e : Cell) : Grid := fun i j =>
  decide (i = 0 ∨ i = far e.1) && decide (j = 0 ∨ j = far e.2)

theorem contains (e : Cell) : val (mask e) e = true := by
  obtain ⟨i, j⟩ := e
  exact (by decide : ∀ x y : Idx, val (mask (x, y)) (x, y) = true) i j

theorem common (e : Cell) : val (mask e) anchor = true := by
  obtain ⟨i, j⟩ := e
  exact (by decide : ∀ x y : Idx, val (mask (x, y)) anchor = true) i j

def even (Z : Grid) := ∀ b : Bool, ∀ i : Idx, parity (see Z (b, i)) = false

theorem lawful (e : Cell) : even (mask e) := by
  obtain ⟨i, j⟩ := e
  exact (by decide : ∀ x y : Idx, ∀ b : Bool, ∀ k : Idx,
    parity (see (mask (x, y)) (b, k)) = false) i j

private def side (k i : Idx) := decide (i = 0 ∨ i = far k)

private def bits (a b c : Bool) : Triple := fun i =>
  if i = 0 then a else if i = 1 then b else c

private theorem bits_eq (t : Triple) : bits (t 0) (t 1) (t 2) = t := by
  funext i
  have h := (by decide : ∀ j : Idx, j = 0 ∨ j = 1 ∨ j = 2) i
  rcases h with rfl | rfl | rfl <;> rfl

/-- The two allowed entries of an even line must agree. -/
private theorem copy_line (k : Idx) (t : Triple) (p : parity t = false)
    (off : ∀ i, side k i = false → t i = false) (j : Idx) :
    t j = (t k && side k j) := by
  have h : ∀ x y : Idx, ∀ a b c : Bool,
      parity (bits a b c) = false →
      (∀ i, side x i = false → bits a b c i = false) →
      bits a b c y = (bits a b c x && side x y) := by decide
  have line := h k j (t 0) (t 1) (t 2)
  rw [bits_eq t] at line
  exact line p off

/-- Copy along a row and then along the column through the chosen cell. -/
theorem rigid (e : Cell) (Z : Grid) (ok : even Z)
    (off : ∀ f, val (mask e) f = false → val Z f = false) :
    ∀ f, val Z f = (val Z e && val (mask e) f) := by
  obtain ⟨i, j⟩ := e
  rintro ⟨r, s⟩
  have row : Z r s = (Z r j && side j s) := by
    refine copy_line j (Z r) (ok false r) ?_ s
    intro k hk
    exact off (r, k) (by
      change (side i r && side j k) = false
      simp [hk])
  have col : Z r j = (Z i j && side i r) := by
    refine copy_line i (fun k => Z k j) (ok true j) ?_ r
    intro k hk
    exact off (k, j) (by
      change (side i k && side j j) = false
      simp [hk])
  change Z r s = (Z i j && (side i r && side j s))
  rw [row, col, Bool.and_assoc]

end Rectangle
