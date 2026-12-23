import K15Code

/-! # The closed plate and the very same cut plate

The variable and row names are zero-based throughout. In the open
plate the old position 2 stores the new internal z. Position 3 is
unused and held at zero for a canonical representation of its 14 wires.
-/
namespace K15Board
open K15Code
abbrev W := Fin 15 → Bool

def one (x y z : Bool) := read13b (hit x y z)=true

def plate (x : W) :=
  one (x 0) (x 1) (x 13) ∧ one (x 0) (x 2) (x 5) ∧ one (x 0) (x 3) (x 10) ∧
  one (x 1) (x 4) (x 6) ∧ one (x 1) (x 5) (x 11) ∧ one (x 2) (x 10) (x 11) ∧
  one (x 2) (x 13) (x 14) ∧ one (x 3) (x 4) (x 8) ∧ one (x 3) (x 6) (x 9) ∧
  one (x 4) (x 12) (x 14) ∧ one (x 5) (x 7) (x 8) ∧ one (x 6) (x 7) (x 12) ∧
  one (x 7) (x 9) (x 14) ∧ one (x 8) (x 10) (x 13) ∧ one (x 9) (x 11) (x 12)

def cut (p q r : Bool) (x : W) := x 3=false ∧
  one (x 0) (x 1) (x 13) ∧ one (x 0) p (x 5) ∧ one (x 0) q (x 10) ∧
  one (x 1) (x 4) (x 6) ∧ one (x 1) (x 5) (x 11) ∧ one (x 2) (x 10) (x 11) ∧
  one (x 2) (x 13) (x 14) ∧ one (x 2) (x 4) (x 8) ∧ one r (x 6) (x 9) ∧
  one (x 4) (x 12) (x 14) ∧ one (x 5) (x 7) (x 8) ∧ one (x 6) (x 7) (x 12) ∧
  one (x 7) (x 9) (x 14) ∧ one (x 8) (x 10) (x 13) ∧ one (x 9) (x 11) (x 12)

def answer : W := fun j => decide (j.val ∈ [0,6,8,11,14])
def other : W := fun j => decide (j.val ∈ [4,7,11,13])
def fill (p : Bool) := if p then other else answer

theorem true_word : plate answer := by simp only [plate,one,K15Code.exact];decide

theorem alternate : ∀ p, cut p p p (fill p) := by
  intro p;cases p <;> simp only [cut,one,K15Code.exact] <;> decide

theorem all_bits (x : W) :
    (0 ≤ bit (x 0) ∧ bit (x 0) ≤ 1) ∧ (0 ≤ bit (x 1) ∧ bit (x 1) ≤ 1) ∧
    (0 ≤ bit (x 2) ∧ bit (x 2) ≤ 1) ∧ (0 ≤ bit (x 3) ∧ bit (x 3) ≤ 1) ∧
    (0 ≤ bit (x 4) ∧ bit (x 4) ≤ 1) ∧ (0 ≤ bit (x 5) ∧ bit (x 5) ≤ 1) ∧
    (0 ≤ bit (x 6) ∧ bit (x 6) ≤ 1) ∧ (0 ≤ bit (x 7) ∧ bit (x 7) ≤ 1) ∧
    (0 ≤ bit (x 8) ∧ bit (x 8) ≤ 1) ∧ (0 ≤ bit (x 9) ∧ bit (x 9) ≤ 1) ∧
    (0 ≤ bit (x 10) ∧ bit (x 10) ≤ 1) ∧ (0 ≤ bit (x 11) ∧ bit (x 11) ≤ 1) ∧
    (0 ≤ bit (x 12) ∧ bit (x 12) ≤ 1) ∧ (0 ≤ bit (x 13) ∧ bit (x 13) ≤ 1) ∧
    (0 ≤ bit (x 14) ∧ bit (x 14) ≤ 1) := by
  repeat' first | exact bound _ | constructor

set_option maxHeartbeats 8000000 in
theorem unique (x : W) (a : plate x) : x=answer := by
  simp only [plate,one,K15Code.exact] at a
  have h := all_bits x
  have p : bit (x 0) + 2 * bit (x 3)=1 := by omega
  have q : bit (x 8) + 2 * bit (x 5)=1 := by omega
  funext i;apply bit_inj
  have idx : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 := by omega
  rcases idx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    first | (change _ = (1:Int);omega) | (change _ = (0:Int);omega)

set_option maxHeartbeats 8000000 in
theorem through {x : W} {p q r : Bool} (a : cut p q r x) : p=q ∧ q=r ∧ x=fill p := by
  simp only [cut,one,K15Code.exact] at a
  have h := all_bits x
  have u := bound p;have v := bound q;have w := bound r
  have spare : bit (x 3)=0 := by rw [a.1];rfl
  have z : 2*bit (x 2)=bit (x 10)+bit (x 12) := by omega
  have z0 : bit (x 2)=0 := by omega
  have pq : p=q := bit_inj (by omega)
  have qr : q=r := bit_inj (by omega)
  refine ⟨pq,qr,?_⟩
  subst r;subst q
  funext i;apply bit_inj
  have idx : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 := by omega
  rcases idx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [show bit (fill p 0) = 1-bit p by cases p <;> rfl];omega
  · rw [show bit (fill p 1) = 0 by cases p <;> rfl];omega
  · rw [show bit (fill p 2) = 0 by cases p <;> rfl];omega
  · rw [show bit (fill p 3) = 0 by cases p <;> rfl];omega
  · rw [show bit (fill p 4) = bit p by cases p <;> rfl];omega
  · rw [show bit (fill p 5) = 0 by cases p <;> rfl];omega
  · rw [show bit (fill p 6) = 1-bit p by cases p <;> rfl];omega
  · rw [show bit (fill p 7) = bit p by cases p <;> rfl];omega
  · rw [show bit (fill p 8) = 1-bit p by cases p <;> rfl];omega
  · rw [show bit (fill p 9) = 0 by cases p <;> rfl];omega
  · rw [show bit (fill p 10) = 0 by cases p <;> rfl];omega
  · rw [show bit (fill p 11) = 1 by cases p <;> rfl];omega
  · rw [show bit (fill p 12) = 0 by cases p <;> rfl];omega
  · rw [show bit (fill p 13) = bit p by cases p <;> rfl];omega
  · rw [show bit (fill p 14) = 1-bit p by cases p <;> rfl];omega

theorem copier (p q r : Bool) : (∃! x, cut p q r x) ↔ p=q ∧ q=r := by
  constructor
  · rintro ⟨x,h,_⟩;exact ⟨(through h).1,(through h).2.1⟩
  · rintro ⟨rfl,rfl⟩;exact ⟨fill p,alternate p,fun _ e => (through e).2.2⟩
end K15Board
