import CTop

/-! A legitimate knot-colouring counterexample to extending the
medial transfer argument to all quandles. Entries use the transpositions
(12),(13),(14),(23),(24),(34) of S₄, in that order. All laws used by
the proof are checked on the finite operation itself. -/
namespace KnotRoundTrip.Next.Six
open PNP.TriangleSimulation
open scoped Classical
abbrev Q := Fin 6

def row (a b c d e f : Q) (i : Q) :=
  if i=0 then a else if i=1 then b else if i=2 then c else if i=3 then d else if i=4 then e else f

def op : Q → Q → Q
  | 0 => row 0 3 4 1 2 5
  | 1 => row 3 1 5 0 4 2
  | 2 => row 4 5 2 3 0 1
  | 3 => row 1 0 2 3 5 4
  | 4 => row 2 1 0 5 4 3
  | 5 => row 0 2 1 4 3 5

def base : Q → Fin 3
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 2 | 4 => 1 | 5 => 0

def fibre : Q → Bool
  | 0 => false | 1 => false | 2 => true | 3 => false | 4 => true | 5 => true

theorem laws :
    (∀ a, op a a=a) ∧
    (∀ a b, op a (op a b)=b) ∧
    (∀ a b c, op a (op b c)=op (op a b) (op a c)) ∧
    op (op 0 1) (op 2 1) ≠ op (op 0 2) (op 1 1) := by
  decide +kernel

theorem components :
    (∀ a b, base a=base b → fibre a=fibre b → a=b) ∧
    (∀ a b, base (op a b)=2*base a-base b) ∧
    (∀ a b, fibre (op a b)=(fibre b ^^ (decide (base a≠base b) && fibre a))) := by
  decide +kernel

def B (a b : Q) := (op a b,a)
def left (v : Q × Q × Q) : Q × Q × Q := ((B v.1 v.2.1).1,(B v.1 v.2.1).2,v.2.2)
def right (v : Q × Q × Q) : Q × Q × Q := (v.1,B v.2.1 v.2.2)
theorem braid (v : Q × Q × Q) :
    left (right (left v))=right (left (right v)) := by
  simp only [left,right,B,Prod.mk.injEq,and_true]
  exact (laws.2.2.1 _ _ _).symm

def seed (s : Fin 5) : Q := if s=1 then 5 else if s=2 ∨ s=4 then 1 else 0
def p : Probe := ⟨1,6,⟨op,seed⟩⟩

theorem seed_same : base (seed 0)=base (seed 1) := rfl

end KnotRoundTrip.Next.Six
