import ThirdFuse

/-! Retention of absolute wire indices under a paid gate append. -/
namespace CoastlineQ.NativeJoin
open Complexity Complexity.CircuitCode
open scoped Classical
noncomputable section

def stores (C : RawCircuit) (x : List Bool) (i : ℕ) (b : Bool) :=
  ∃ s, RawCircuit.evalAux? C x.toArray=some s ∧ s[i]?=some b
def extendsPins (C D : RawCircuit) (x : List Bool) :=
  ∀ {i b}, stores C x i b → stores D x i b

variable {C : RawCircuit} {x : List Bool} {i j : ℕ} {a b : Bool}
theorem from_pool (ok : C.TopologicallyWellFormed x.length) (h : i<x.length+C.length) :
    stores C x i (pin C i x) := by
  have yes := (RawCircuit.evalAux?_isSome_iff C x.toArray).mpr (by simpa using ok)
  obtain ⟨s,t⟩ := Option.isSome_iff_exists.mp yes
  have size := RawCircuit.evalAux?_size t
  have l : i<s.size := by rw [size];simpa using h
  exact ⟨s,t,by simp [pin,t,l]⟩

theorem original_bit (ok : C.TopologicallyWellFormed x.length) (h : x[i]?=some a) :
    stores C x i a := by
  have yes := (RawCircuit.evalAux?_isSome_iff C x.toArray).mpr (by simpa using ok)
  obtain ⟨s,t⟩ := Option.isSome_iff_exists.mp yes
  have l : i<x.toArray.size := by
    rw [List.size_toArray]
    exact (List.getElem?_eq_some_iff.mp h).choose
  exact ⟨s,t,(RawCircuit.evalAux?_preserves_prefix_internal t l).trans (by simpa)⟩

theorem push (op : AndOrOp) (l r : Bool) (left : stores C x i a) (right : stores C x j b) :
    let g : RawGate := ⟨op,i,j,l,r⟩
    extendsPins C (C++[g]) x ∧ stores (C++[g]) x (x.length+C.length) (g.eval a b) := by
  intro g
  obtain ⟨s,p,u⟩ := left
  obtain ⟨t,q,v⟩ := right
  have ts : t=s := Option.some.inj (q.symm.trans p)
  subst t
  have sz : s.size=x.length+C.length := by simpa using RawCircuit.evalAux?_size p
  have e : RawCircuit.evalAux? (C++[g]) x.toArray=some (s.push (g.eval a b)) := by
    rw [RawCircuit.evalAux?_append_internal,p]
    simp [RawCircuit.evalAux?,g,u,v]
  constructor
  · rintro k value ⟨z,h,actual⟩
    have zs : z=s := Option.some.inj (h.symm.trans p)
    subst z
    have lt : k<s.size := (Array.getElem?_eq_some_iff.mp actual).choose
    exact ⟨_,e,by rw [Array.getElem?_push,ite_eq_right lt.ne];exact actual⟩
  · exact ⟨_,e,by rw [Array.getElem?_push,ite_eq_left sz.symm]⟩

theorem output {g : RawGate} (v : stores (C++[g]) x (x.length+C.length) b) :
    RawCircuit.eval? (C++[g]) x=some b := by
  obtain ⟨s,h,l⟩ := v
  simp [RawCircuit.eval?,h,l]

def invGate (i j : ℕ) : RawGate := ⟨.or,i,j,false,true⟩
def permit (i j : ℕ) : RawGate := ⟨.or,i,j,true,false⟩

theorem negative (u : stores C x i a) (v : stores C x j b) :
    extendsPins C (C++[invGate i j]) x ∧
    stores (C++[invGate i j]) x (x.length+C.length) (a || !b) := by
  have e := push .or false true u v
  cases a <;> cases b <;> exact e

theorem allow (u : stores C x i a) (v : stores C x j b) :
    extendsPins C (C++[permit i j]) x ∧
    stores (C++[permit i j]) x (x.length+C.length) (!a || b) := by
  have e := push .or true false u v
  cases a <;> cases b <;> exact e

theorem requireBoth (u : stores C x i a) (v : stores C x j b) :
    extendsPins C (C++[cap i j]) x ∧
    stores (C++[cap i j]) x (x.length+C.length) (a && b) := by
  have e := push .and false false u v
  cases a <;> cases b <;> exact e

end
end CoastlineQ.NativeJoin
#print axioms CoastlineQ.NativeJoin.push
#print axioms CoastlineQ.NativeJoin.output
