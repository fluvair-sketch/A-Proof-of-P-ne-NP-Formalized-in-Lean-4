import QuantRaw

/-! Two positions chosen before the three output letters distinguish
any three different words of a common length. One point of this
two-bit domain can be isolated positively or negatively in five
formula gates. -/
namespace CoastlineQ.Own.Cube.HornPaint
open Complexity Complexity.CircuitCode
open KnotRoundTrip.Next.Coast
open Native (Bits)
open BoolFormula (var neg conj disj tru fls)
open scoped Classical
noncomputable section

def key (i j : ℕ) (x : Bits) := (Table.atBit x i,Table.atBit x j)

theorem coordinates {w : ℕ} {x y z : Bits}
    (hx : x.length=w) (hy : y.length=w) (hz : z.length=w)
    (xy : x≠y) (xz : x≠z) (yz : y≠z) :
    ∃ i<w, ∃ j<w, i≠j ∧ key i j x≠key i j y ∧
      key i j x≠key i j z ∧ key i j y≠key i j z := by
  obtain ⟨i,hi,diff⟩ := Table.split_bit hx hy xy
  by_cases e : Table.atBit x i=Table.atBit z i
  · obtain ⟨j,hj,sep⟩ := Table.split_bit hx hz xz
    refine ⟨i,hi,j,hj,?_,fun p => diff (congrArg Prod.fst p),
      fun p => sep (congrArg Prod.snd p),fun p => diff (e.trans (congrArg Prod.fst p).symm)⟩
    intro h
    exact sep (h ▸ e)
  have same : Table.atBit y i=Table.atBit z i :=
    (by decide : ∀ a b c : Bool, a≠b → a≠c → b=c) _ _ _ diff e
  obtain ⟨j,hj,sep⟩ := Table.split_bit hy hz yz
  refine ⟨i,hi,j,hj,?_,fun p => diff (congrArg Prod.fst p),
    fun p => e (congrArg Prod.fst p),fun p => sep (congrArg Prod.snd p)⟩
  intro h
  exact sep (h ▸ same)

def literal (i : ℕ) (b : Bool) := if b then var i else neg (var i)

def mark (i j : ℕ) (x : Bool × Bool) (a : Bool) :=
  if a then conj (literal i x.1) (literal j x.2)
  else disj (literal i (!x.1)) (literal j (!x.2))

def Tiny (i j : ℕ) (f : BoolFormula) :=
  f.size≤5 ∧ ∀ k∈f.vars, k=i ∨ k=j

theorem tiny_mark (i j : ℕ) (x : Bool × Bool) (a : Bool) : Tiny i j (mark i j x a) := by
  obtain ⟨u,v⟩ := x
  cases a <;> cases u <;> cases v <;>
    simp [Tiny,mark,literal,BoolFormula.size,BoolFormula.vars]

theorem mark_eval (i j : ℕ) (x : Bool × Bool) (a : Bool) (r : ℕ → Bool) :
    (mark i j x a).eval r=if (r i,r j)=x then a else !a := by
  obtain ⟨u,v⟩ := x
  cases a <;> cases u <;> cases v <;> cases h : r i <;> cases l : r j <;>
    simp [mark,literal,BoolFormula.eval,h,l]

/-- In a nonconstant triple exactly one color occurs once. -/
def plan (i j : ℕ) (x y z : Bool × Bool) (a b c : Bool) :=
  if a=b then (if b=c then (if a then tru else fls) else mark i j z c)
  else if b=c then mark i j x a else mark i j y b

def value (x y z : Bool × Bool) (a b c : Bool) (t : Bool × Bool) :=
  if a=b then (if b=c then a else (if t=z then c else !c))
  else if b=c then (if t=x then a else !a) else (if t=y then b else !b)

theorem tiny_plan (i j : ℕ) (x y z : Bool × Bool) (a b c : Bool) :
    Tiny i j (plan i j x y z a b c) := by
  unfold plan
  split
  · split
    · cases a <;> simp [Tiny,BoolFormula.size,BoolFormula.vars]
    exact tiny_mark _ _ _ _
  split <;> exact tiny_mark _ _ _ _

theorem plan_eval (i j : ℕ) (x y z : Bool × Bool) (a b c : Bool) (r : ℕ → Bool) :
    (plan i j x y z a b c).eval r=value x y z a b c (r i,r j) := by
  unfold plan value
  split
  · split
    · cases a <;> rfl
    exact mark_eval _ _ _ _ _
  split <;> exact mark_eval _ _ _ _ _

theorem pattern {x y z : Bool × Bool} (xy : x≠y) (xz : x≠z) (yz : y≠z) (a b c : Bool) :
    value x y z a b c x=a ∧ value x y z a b c y=b ∧ value x y z a b c z=c := by
  cases a <;> cases b <;> cases c <;>
    simp [value,xy,xz,yz,Ne.symm xy,Ne.symm xz,Ne.symm yz]

end
end CoastlineQ.Own.Cube.HornPaint
#print axioms CoastlineQ.Own.Cube.HornPaint.coordinates
#print axioms CoastlineQ.Own.Cube.HornPaint.tiny_plan
#print axioms CoastlineQ.Own.Cube.HornPaint.plan_eval
#print axioms CoastlineQ.Own.Cube.HornPaint.pattern
