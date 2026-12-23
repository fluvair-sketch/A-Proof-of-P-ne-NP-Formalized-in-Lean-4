import Continuations
import ReturnWords

/-! # A four-history test that returns the calibration and changes its future

Index 0 is R, 1 is P, 2 is S, 3 is T. A test of R/P steers S, and
an intervening test of P/T steers R. The production and paired orders
agree on the old R/P after the word, even when a continuation separates.
-/
namespace Relay
open Calibrate RewriteGate MemoryQuotient
abbrev Id := Fin 4
abbrev V := Calibrate.Vector Id
abbrev G := Gate Id

def target : G := ⟨2,1,3,by decide,by decide,by decide⟩
def pivot : Spare target := ⟨0,by decide,by decide,by decide⟩
def probe : G := ⟨0,1,2,by decide,by decide,by decide⟩
def old (p : V) := Calibrate.read p 0 1
def guard (p : V) := Calibrate.read p 1 3
def nextBit (p : V) := old (step p probe)

theorem use_twice (p : V) :
    old (step p (a pivot)) = old p ∧
    old (step (step p (a pivot)) (b pivot)) = (old p ^^ !guard p) ∧
    old (play p (cross pivot)) = old p :=
  ⟨first_read pivot p,middle pivot p,restore pivot p⟩

theorem next (p : V) : nextBit p = !(Calibrate.read p 0 2) := Continuations.sample p probe

theorem fork (p : V) :
    old (play p (cross pivot)) = old (play p (cancel pivot)) ∧
    (nextBit (play p (cross pivot)) ≠ nextBit (play p (cancel pivot)) ↔ guard p=false) := by
  rw [idle]
  refine ⟨(use_twice p).2.2,?_⟩
  rw [implements,next,next]
  have r : step p target 0 = p 0 := ite_eq_right (by decide : (0:Id) ≠ target.dst)
  have s : step p target 2 = (p 2 ^^ !guard p) := ite_eq_left rfl
  unfold Calibrate.read
  rw [r,s]
  exact (by decide : ∀ u v z : Bool, ((!(u ^^ (v ^^ !z))) ≠ (!(u ^^ v)) ↔ z=false)) _ _ _

/-- The old memory transaction selects a different real address after
one more command. The two continuations are literally the same command. -/
def addr (p : V) := if old p then Rotor.lower else Geometry.center

theorem different (p : V) (on : guard p=false) :
    addr (play p (cross pivot ++ [probe])) ≠ addr (play p (cancel pivot ++ [probe])) := by
  have ne := (fork p).2.mpr on
  rw [Nesting.split,Nesting.split]
  exact (by decide : ∀ x y : Bool, x ≠ y →
    (if x then Rotor.lower else Geometry.center) ≠ (if y then Rotor.lower else Geometry.center)) _ _ ne

/-- Exact restoration includes all hidden bank entries, not just R/P. -/
theorem physical {z : Bank Id} (h : ready Geometry.center z) :
    let y := path Geometry.center z (cross pivot)
    screen y = screen z ∧
    y 0 = z 0 ∧ y 1 = z 1 ∧ y 3 = z 3 ∧
    (guard (pages z)=false → y 2 = TwoCopies.mate (z 2)) := by
  have e : path Geometry.center z (cross pivot) = path Geometry.center z [target] :=
    ReturnWords.same_result h (u:=cross pivot) (v:=[target]) (implements pivot _)
  refine ⟨ReturnWords.blind h _,?_,?_,?_,?_⟩
  · rw [e];rfl
  · rw [e];rfl
  · rw [e];rfl
  · intro on
    rw [e]
    change Calibrate.physical Geometry.center z target target.dst = _
    rw [at_target,orders,ite_eq_left (by change (!guard (pages z))=true;rw [on];rfl)]
    exact (MemoryBit.opposite (h 2)).1
end Relay
