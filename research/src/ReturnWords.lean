import Nesting
import MemoryQuotient

/-! # The substitution restores physical tables, not just flags

Only a common active address is needed. Every initial table is a legal
record and its paired mate at e has exactly the same nine differences.
All programs below are interpreted by four actual old contacts per gate.
-/
namespace ReturnWords
open TwinSheet Geometry Rectangle FourStroke Calibrate Nesting

def dual (e : Cell) (P : Pairing) := shift P (patch e) (allowed e)

theorem twice (e : Cell) (P : Pairing) : dual e (dual e P) = P := TwinSheet.twice _ _ _

theorem invert (e : Cell) (P : Pairing) : bit (dual e P) = !bit P := shiftbit _ _

theorem directly (e : Cell) (P : Pairing) (f : Cell) : showAt (dual e P) f = showAt P f :=
  stays P (patch e) (allowed e) f

variable {I : Type} [DecidableEq I]

theorem endpoints {e : Cell} {z : Bank I} (h : ready e z) (g : Gate I) (i : I) :
    physical e z g i = z i ∨ physical e z g i = dual e (z i) := by
  by_cases hi : i = g.dst
  · subst i;rw [at_target,orders];split
    · exact Or.inr (FourStroke.full (h g.dst))
    · exact Or.inl (FourStroke.flat_id _ _)
  · exact Or.inl (ite_eq_right hi)

theorem pair {e : Cell} {z : Bank I} (h : ready e z) (w : List (Gate I)) (i : I) :
    path e z w i = z i ∨ path e z w i = dual e (z i) := by
  induction w generalizing z with
  | nil => exact Or.inl rfl
  | cons g w ih =>
    have r := ih (ready_step h g)
    rcases endpoints h g i with eq|eq
    · rw [eq] at r;exact r
    · rw [eq,twice] at r;exact r.symm

theorem preserve {e : Cell} {z : Bank I} (h : ready e z) (w : List (Gate I)) (i : I) (f : Cell) :
    showAt (path e z w i) f = showAt (z i) f := by
  rcases pair h w i with a|a
  · rw [a]
  · rw [a,directly]

theorem same_result {e : Cell} {z : Bank I} (h : ready e z) {u v : List (Gate I)}
    (equal : play (pages z) u = play (pages z) v) : path e z u = path e z v := by
  rw [← project h,← project h] at equal
  funext i
  have k : bit (path e z u i) = bit (path e z v i) := congrFun equal i
  rcases pair h u i with a|a <;> rcases pair h v i with b|b <;>
    rw [a,b] at k ⊢ <;> first | rfl | (rw [invert] at k;cases c : bit (z i) <;> simp [c] at k)

theorem equal_depth (pick : Alloc I) (n : ℕ) (g : Gate I) {e : Cell} {z : Bank I}
    (h : ready e z) :
    path e z (expand pick n g) = physical e z g ∧ path e z (flat pick n g) = z := by
  have one : path e z (expand pick n g) = path e z [g] :=
    same_result h (u:=expand pick n g) (v:=[g]) (unfolds pick n _ _)
  have none : path e z (flat pick n g) = path e z [] :=
    same_result h (u:=flat pick n g) (v:=[]) (Nesting.flat_id pick n _ _)
  exact ⟨one,none⟩

theorem blind {z : Bank I} (h : ready center z) (w : List (Gate I)) :
    MemoryQuotient.screen (path center z w) = MemoryQuotient.screen z := by
  funext i
  change TwoCopies.view (path center z w i) = TwoCopies.view (z i)
  rcases pair h w i with a|a
  · rw [a]
  · rw [a];exact TwoCopies.snapshot _

theorem replay (e : Cell) (z : Bank I) (u v : List (Gate I)) :
    path e (path e z (u++v)) v.reverse = path e z u := by
  have eq : path e z (u++v) = path e (path e z u) v := List.foldl_append
  rw [eq,Calibrate.rewind]
end ReturnWords
