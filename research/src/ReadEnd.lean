import PNP.TriangleSimulation
import Complexitylib.Encoding.Pairing

/-!
# A level-three observation of the last two bits

At degree one the right padding consists of exactly two blanks. On bits the
operation is implication. The first two layers turn `b 0 2 2` into `b 0`.
No assumption on the row to the left of this suffix is needed.
-/

namespace ReadEnd
open PNP.TriangleSimulation

/-- Rows, in order: `1 1 0`, `0 1 0`, `0 1 2`. -/
def op (x y : Fin 3) : Fin 3 :=
  if y = 1 then 1
  else if y = 2 then (if x = 2 then 2 else 0)
  else if x = 0 then 1 else 0

def seed (a : Fin 5) : Fin 3 :=
  if a = 4 then 2 else if a = 1 then 1 else 0

def probe : Probe := ⟨1, 3, ⟨op, seed⟩⟩

private def digit (b : Bool) : Fin 3 := if b then 1 else 0

/-- A final one remains a final one in every shorter row. -/
private theorem last_one (s : Nat) (r : Row (Fin 3) (1 + s))
    (h : r ⟨s, by omega⟩ = 1) : shrink op 1 s r 0 = 1 := by
  induction s with
  | zero => exact h
  | succ s ih =>
    change shrink op 1 s (merge op r) 0 = 1
    apply ih
    change op (r ⟨s, by omega⟩) (r ⟨s + 1, by omega⟩) = 1
    rw [h]
    rfl

/-- A final `1 0` remains `1 0` until the very last merge, which gives zero. -/
private theorem last_ten (s : Nat) (r : Row (Fin 3) (1 + (s + 1)))
    (h : r ⟨s, by omega⟩ = 1) (k : r ⟨s + 1, by omega⟩ = 0) :
    shrink op 1 (s + 1) r 0 = 0 := by
  induction s with
  | zero =>
    change op (r ⟨0, by omega⟩) (r ⟨1, by omega⟩) = 0
    rw [h, k]
    rfl
  | succ s ih =>
    change shrink op 1 (s + 1) (merge op r) 0 = 0
    apply ih
    · change op (r ⟨s, by omega⟩) (r ⟨s + 1, by omega⟩) = 1
      rw [h]
      rfl
    · change op (r ⟨s + 1, by omega⟩) (r ⟨s + 2, by omega⟩) = 0
      rw [h, k]
      rfl

private theorem last_bit_zero (s : Nat) (r : Row (Fin 3) (1 + (s + 1))) (b : Bool)
    (h : r ⟨s, by omega⟩ = digit b) (k : r ⟨s + 1, by omega⟩ = 0) :
    shrink op 1 (s + 1) r 0 = digit (!b) := by
  cases b with
  | false =>
    change shrink op 1 s (merge op r) 0 = 1
    apply last_one
    change op (r ⟨s, by omega⟩) (r ⟨s + 1, by omega⟩) = 1
    rw [h, k]
    rfl
  | true => exact last_ten s r h k

/-- The two parallel steps at the right boundary are
`b 0 2 2` → `(!b) 0 2` → `b 0`. -/
private theorem padded (s : Nat) (r : Row (Fin 3) (1 + (s + 3))) (b : Bool)
    (h : r ⟨s, by omega⟩ = digit b) (k : r ⟨s + 1, by omega⟩ = 0)
    (u : r ⟨s + 2, by omega⟩ = 2) (v : r ⟨s + 3, by omega⟩ = 2) :
    shrink op 1 (s + 3) r 0 = digit (!b) := by
  change shrink op 1 (s + 1) (merge op (merge op r)) 0 = digit (!b)
  apply last_bit_zero s _ b
  · change op (op (r ⟨s, by omega⟩) (r ⟨s + 1, by omega⟩))
        (op (r ⟨s + 1, by omega⟩) (r ⟨s + 2, by omega⟩)) = digit b
    rw [h, k, u]
    cases b <;> rfl
  · change op (op (r ⟨s + 1, by omega⟩) (r ⟨s + 2, by omega⟩))
        (op (r ⟨s + 2, by omega⟩) (r ⟨s + 3, by omega⟩)) = 0
    rw [k, u, v]
    rfl

private theorem suffix_site (w : Word) (b : Bool) (j : Nat) :
    initial seed (w ++ [b, false]) (Int.ofNat (w.length + j + 1)) =
      initial seed [b, false] (Int.ofNat (j + 1)) := by
  unfold initial
  rw [symbolAt, symbolAt, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]

private theorem read_apex (w : Word) (b : Bool) :
    apex op (radius 1 (w ++ [b, false])) (initial seed (w ++ [b, false])) =
      digit (!b) := by
  let R := radius 1 (w ++ [b, false])
  let s := R + w.length + 1
  let x := initial seed (w ++ [b, false])
  have hR : R = w.length + 4 := by simp [R, radius]
  have hs : 2 * R = s + 3 := by dsimp only [s]; omega
  have tail (j : Nat) : x (-(R : Int) + ((s + j : Nat) : Int)) =
      initial seed [b, false] (Int.ofNat (j + 1)) := by
    rw [show -(R : Int) + ((s + j : Nat) : Int) = ((w.length + j + 1 : Nat) : Int)
      by dsimp only [s]; omega]
    exact suffix_site w b j
  change shrink op 1 (2 * R) (window (1 + 2 * R) x (-(R : Int))) 0 = digit (!b)
  rw [hs]
  apply padded s _ b
  · exact (tail 0).trans (by cases b <;> rfl)
  · exact tail 1
  · exact tail 2
  · exact tail 3

/-- With a final zero the probe returns the negation of the preceding bit. -/
theorem probe_answer (w : Word) (b : Bool) :
    probe.answer (w ++ [b, false]) = if b then 0 else 1 := by
  change (apex op (radius 1 (w ++ [b, false])) (initial seed (w ++ [b, false]))).val = _
  rw [read_apex]
  cases b <;> rfl

/-- The same report position works for all prefixes and both values of `b`. -/
theorem read_component : ∃ pick : List Nat → Nat, ∀ (w : Word) (b : Bool),
    pick (signature 3 (w ++ [b, false])) = if b then 0 else 1 := by
  have hc : probe ∈ inventory 3 := mem_inventory.mpr (by decide)
  obtain ⟨pick, hp⟩ := signature_component hc
  exact ⟨pick, fun w b => (hp _).trans (probe_answer w b)⟩

theorem signature_ends_ne (u v : Word) :
    signature 3 (u ++ [true, false]) ≠ signature 3 (v ++ [false, false]) := by
  obtain ⟨pick, hp⟩ := read_component
  intro h
  have bad : (0 : Nat) = 1 :=
    (hp u true).symm.trans ((congrArg pick h).trans (hp v false))
  exact Nat.zero_ne_one bad

theorem signature_pair_ne (x : List Bool) :
    signature 3 (Complexity.pair x [true, false]) ≠
      signature 3 (Complexity.pair x [false, false]) :=
  signature_ends_ne (Complexity.delimit x) (Complexity.delimit x)

end ReadEnd
