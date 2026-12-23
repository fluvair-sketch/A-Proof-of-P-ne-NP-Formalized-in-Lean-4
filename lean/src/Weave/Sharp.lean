import Weave.Cauchy

/-! Exact range and necessity of the odd-filling hypothesis.
A choice of diagram works for *all* odd fillings. The construction is
independent of the filling, so no witness-dependent choice is smuggled in. -/
namespace Weave.Sharp
open Weave.OddCube (Corner Filling Odd delta)
open Weave.SharedFaces (V all8 zero sum4 vxor perm_all8_of_mem)
open Weave.Cauchy (scan scan_eq_one_iff_perm three_scans_force)

abbrev Face := V × V × V × V

structure Diagram where
  common : Face
  arm1 : Face
  arm2 : Face
  arm3 : Face

def row (a b : Face) : List V :=
  [a.1, a.2.1, a.2.2.1, a.2.2.2, b.1, b.2.1, b.2.2.1, b.2.2.2]

def output (d : Diagram) : V × V :=
  (sum4 d.common.1 d.common.2.1 d.common.2.2.1 d.common.2.2.2,
   sum4 d.common.1 d.arm1.1 d.arm2.1 d.arm3.1)

def Accepts (d : Diagram) (f : Filling) : Prop :=
  scan f (row d.common d.arm1) = 1 ∧
  scan f (row d.common d.arm2) = 1 ∧
  scan f (row d.common d.arm3) = 1

theorem necessary {d : Diagram} {f : Filling} (hf : Odd f) (h : Accepts d f) :
    output d ≠ (zero, zero) := three_scans_force hf h.1 h.2.1 h.2.2

/-- Put a designated value first, keeping the same four values. -/
private def lead (b : Face) (v : V) : Face :=
  let (i,j,k,l) := b
  if v == i then b else if v == j then (j,i,k,l) else
  if v == k then (k,i,j,l) else (l,i,j,k)

private def pt (i : Nat) : V := (i / 4 == 1, i / 2 % 2 == 1, i % 2 == 1)
private def quad (a b c d : Nat) : Face := (pt a,pt b,pt c,pt d)

/-- For s ≠ 0 choose a common face A through 0 with XOR s.
For s = 0 choose a coordinate plane avoiding r whenever r ≠ 0. -/
private def partition (s r : V) : Face × Face :=
  match s with
  | (false,false,false) =>
    if r.1 then (quad 0 1 2 3,quad 4 5 6 7) else
    if r.2.1 then (quad 0 1 4 5,quad 2 3 6 7) else (quad 0 2 4 6,quad 1 3 5 7)
  | (false,false,true) => (quad 0 2 4 7,quad 1 3 5 6)
  | (false,true,false) => (quad 0 1 4 7,quad 2 3 5 6)
  | (false,true,true) => (quad 0 1 4 6,quad 2 3 5 7)
  | (true,false,false) => (quad 0 1 2 7,quad 3 4 5 6)
  | (true,false,true) => (quad 0 1 2 6,quad 3 4 5 7)
  | (true,true,false) => (quad 0 1 2 5,quad 3 4 6 7)
  | (true,true,true) => (quad 0 1 2 4,quad 3 5 6 7)

/-- If r is in the complement B, pick r three times. Otherwise, r+s is
in B (for s nonzero); pick the other three entries of B. -/
def realize (s r : V) : Diagram :=
  let (a,b) := partition s r
  let p := lead b r
  if p.1 == r then ⟨a,p,p,p⟩ else
  let q := lead b (vxor r s)
  ⟨a,lead b q.2.1,lead b q.2.2.1,lead b q.2.2.2⟩

private def cover (xs : List V) : Bool := all8.all (fun i => xs.contains i)

private def witnessTest (s r : V) : Bool :=
  let d := realize s r
  ((s,r) == (zero,zero)) ||
    ((output d == (s,r)) && cover (row d.common d.arm1) &&
      cover (row d.common d.arm2) && cover (row d.common d.arm3))

set_option maxHeartbeats 2500000 in
private theorem witness_ok (s r : V) : witnessTest s r = true := by
  rcases s with ⟨a,b,c⟩
  rcases r with ⟨d,e,f⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide +kernel

private theorem covers_perm (a b : Face) (hc : cover (row a b) = true) :
    (row a b).Perm all8 := by
  apply perm_all8_of_mem rfl
  intro v
  have hv : v ∈ all8 := by
    rcases v with ⟨i,j,k⟩
    cases i <;> cases j <;> cases k <;> decide
  have h := List.all_eq_true.mp hc v hv
  simpa using h

/-- Constructive simultaneous sharpness: the witness depends on s,r only. -/
theorem realize_spec (s r : V) (hne : (s,r) ≠ (zero,zero)) :
    output (realize s r) = (s,r) ∧ ∀ f, Odd f → Accepts (realize s r) f := by
  have h := witness_ok s r
  simp only [witnessTest, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨out,h₁⟩,h₂⟩,h₃⟩ := h.resolve_left hne
  refine ⟨out, ?_⟩
  intro f hf
  have aux (a b : Face) (hc : cover (row a b) = true) : scan f (row a b) = 1 :=
    (scan_eq_one_iff_perm hf (xs:=row a b) rfl).mpr (covers_perm a b hc)
  exact ⟨aux _ _ h₁,aux _ _ h₂,aux _ _ h₃⟩

/-- The range is the entire punctured six-bit space. -/
theorem exact_range (s r : V) :
    (∃ d : Diagram, output d = (s,r) ∧ ∀ f, Odd f → Accepts d f) ↔
      (s,r) ≠ (zero,zero) := by
  constructor
  · rintro ⟨d,hd,ha⟩
    rw [← hd]
    exact necessary (f:=delta) (by rfl) (ha delta (by rfl))
  · intro h
    exact ⟨realize s r, realize_spec s r h⟩

/-- An even filling may pass the scan without a permutation. -/
theorem even_counterexample :
    ∃ f : Filling, ∃ xs : List Corner,
      ¬ Odd f ∧ xs.length = 8 ∧ scan f xs = 1 ∧ ¬ xs.Perm all8 := by
  let f : Filling := fun x => !x.1 && !x.2.1
  let xs := [pt 0,pt 2,pt 4,pt 6,pt 0,pt 0,pt 0,pt 0]
  refine ⟨f,xs,?_,rfl,?_,?_⟩
  · intro h
    have : false = true := h
    cases this
  · change scan (fun x => !x.1 && !x.2.1) [pt 0,pt 2,pt 4,pt 6,pt 0,pt 0,pt 0,pt 0] = 1
    decide +kernel
  · intro h
    have hc := Weave.SharedFaces.count_eq_one h (pt 1)
    have : (0:Nat) = 1 := hc
    cases this

end Weave.Sharp
