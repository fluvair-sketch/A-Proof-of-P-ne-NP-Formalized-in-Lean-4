import QuantRaw

/-! A fixed-word equality on the suffix after the public clock.
The clock portion of the marked word is checked at formula
construction time. Only one clock variable is needed to separate
the two chosen consecutive slices. -/
namespace CoastlineQ.Own.Cube.MarkedWord
open Complexity Complexity.CircuitCode
open KnotRoundTrip.Next.Coast
open Native (Bits)
open Quant
open BoolFormula (var tru fls neg conj)
open scoped Classical
noncomputable section

def literal (i : ℕ) (b : Bool) := if b then var i else neg (var i)
def equals (i : ℕ) : Bits → BoolFormula
  | [] => tru
  | b::xs => conj (literal i b) (equals (i+1) xs)

theorem equal_size (i : ℕ) (xs : Bits) :
    (equals i xs).size≤3*xs.length+1 := by
  induction xs generalizing i with
  | nil => simp [equals,BoolFormula.size]
  | cons b xs ih =>
    have len := ih (i+1)
    cases b <;> simp [equals,literal,BoolFormula.size] <;> omega

theorem equal_vars (i : ℕ) (xs : Bits) : Groups.legal (i+xs.length) (equals i xs) := by
  induction xs generalizing i with
  | nil => simp [equals,Groups.legal,BoolFormula.vars]
  | cons b xs ih =>
    intro j h
    have mem : j=i ∨ j∈(equals (i+1) xs).vars := by
      cases b <;> simpa [equals,literal,BoolFormula.vars] using h
    rw [List.length_cons]
    rcases mem with rfl|m
    · omega
    exact (ih _ j m).trans_le (by omega)

theorem equal_read (xs pre v : Bits) (len : v.length=xs.length) :
    (equals pre.length xs).eval (Table.atBit (pre++v))=true ↔ v=xs := by
  induction xs generalizing pre v with
  | nil =>
    have h : v=[] := List.length_eq_zero_iff.mp len
    rw [h]
    exact iff_of_true rfl rfl
  | cons b xs ih =>
    cases v with
    | nil => simp at len
    | cons a v =>
      have first : Table.atBit (pre++a::v) pre.length=a := by
        rw [Table.atBit,List.getElem?_append_right le_rfl,Nat.sub_self]
        rfl
      have rest := ih (pre++[a]) v (Nat.succ.inj len)
      simp only [List.length_append,List.length_singleton,List.append_assoc,List.singleton_append] at rest
      rw [equals,BoolFormula.eval,Bool.and_eq_true,rest,List.cons.injEq]
      cases b <;> cases a <;> simp [literal,BoolFormula.eval,first]

def mark (w t : ℕ) (s : Bits) :=
  if s.take w=Nat.toBits w t then equals w (s.drop w) else fls

theorem mark_size (w t : ℕ) (s : Bits) : (mark w t s).size≤3*(s.length-w)+1 := by
  unfold mark
  split
  · simpa only [List.length_drop] using equal_size w (s.drop w)
  simp [BoolFormula.size]

theorem mark_vars (w t : ℕ) (s : Bits) (room : w≤s.length) :
    Groups.legal s.length (mark w t s) := by
  unfold mark
  split
  · simpa only [List.length_drop,Nat.add_sub_of_le room] using equal_vars w (s.drop w)
  simp [Groups.legal,BoolFormula.vars]

theorem mark_read {w t : ℕ} {x s : Bits} (clock : x.take w=Nat.toBits w t)
    (len : x.length=s.length) :
    (mark w t s).eval (Table.atBit x)=true ↔ x=s := by
  unfold mark
  split
  · next expected =>
    have tail := equal_read (s.drop w) (x.take w) (x.drop w) (by rw [List.length_drop,List.length_drop,len])
    rw [List.take_append_drop,clock,Nat.length_toBits] at tail
    rw [tail]
    constructor
    · intro eq
      calc
        x = x.take w++x.drop w := (List.take_append_drop _ _).symm
        _ = s.take w++s.drop w := by rw [eq,clock,expected]
        _ = s := List.take_append_drop _ _
    intro eq;rw [eq]
  next wrong =>
    exact iff_of_false (by simp [BoolFormula.eval]) (fun e => wrong (e ▸ clock))

def shade (f : BoolFormula) (a b : Bool) :=
  if a then (if b then tru else neg f) else (if b then f else fls)

theorem shade_read (f : BoolFormula) (a b : Bool) (e : ℕ → Bool) :
    (shade f a b).eval e=if f.eval e=true then b else a := by
  cases a <;> cases b <;> cases h : f.eval e <;> simp [shade,BoolFormula.eval,h]

theorem shade_size (f : BoolFormula) (a b : Bool) : (shade f a b).size≤f.size+1 := by
  cases a <;> cases b <;> simp [shade,BoolFormula.size]

theorem shade_vars {w : ℕ} {f : BoolFormula} (h : Groups.legal w f) (a b : Bool) :
    Groups.legal w (shade f a b) := by
  cases a <;> cases b <;> simp [Groups.legal,shade,BoolFormula.vars] at h ⊢ <;> exact h

def branch (i : ℕ) (old c : Bool) (f : BoolFormula) :=
  let z := if c then tru else fls
  if old then Table.branch i f z else Table.branch i z f

theorem branch_read (i : ℕ) (old c : Bool) (f : BoolFormula) (x : Bits) :
    (branch i old c f).eval (Table.atBit x)=
      if Table.atBit x i = old then f.eval (Table.atBit x) else c := by
  cases old <;> cases c <;> cases h : Table.atBit x i <;>
    simp [branch,Table.eval,h,BoolFormula.eval]

theorem branch_size (i : ℕ) (old c : Bool) (f : BoolFormula) : (branch i old c f).size=f.size+7 := by
  cases old <;> cases c <;> simp [branch,Table.cost,BoolFormula.size] <;> omega

theorem branch_vars {w i : ℕ} (small : i<w) (old c : Bool) {f : BoolFormula}
    (ok : Groups.legal w f) : Groups.legal w (branch i old c f) := by
  intro j mem
  have eq : j=i ∨ j∈f.vars := by
    cases old <;> cases c <;>
      simp [branch,Table.branch,BoolFormula.vars] at mem <;> tauto
  exact eq.elim (fun e => e.trans_lt small) (ok j)

end
end CoastlineQ.Own.Cube.MarkedWord
#print axioms CoastlineQ.Own.Cube.MarkedWord.mark_read
#print axioms CoastlineQ.Own.Cube.MarkedWord.branch_read
