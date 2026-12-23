import CoastTree

/-! Serialize the selected labels in the existing two-input
circuit code. Count unary references and the gate counter.
Any number of extra bits at the end would invalidate this code. -/
namespace KnotRoundTrip.Next.Coast.Table
open Complexity Complexity.CircuitCode
open scoped Classical
noncomputable section
variable {N K w j m : ℕ} {x y : Bits} {S : Finset Bits}


def price (w n : ℕ) := n+1+n*(2*(w+n)+5)
theorem mono (s : j≤m) : price w j≤price w m := by
  exact Nat.add_le_add (by omega) (Nat.mul_le_mul s (by omega))

theorem compiled {a : BoolFormula} (p : 0<w) (f : Bits → Bool) (e : fits w S f a) :
    (a.compileRaw w).WellFormed w ∧ (a.compileRaw w).encode.length≤price w a.size ∧
    ∀ x∈S, x.length=w → (a.compileRaw w).eval? x=some (f x) := by
  let _ : NeZero w := ⟨p.ne'⟩
  have r := a.topologicallyWellFormed_compileRaw w e.1
  have pos := a.one_le_size
  have l := a.length_compileRaw w
  have n : a.compileRaw w≠[] := fun d => by rw [d,List.length_nil] at l;omega
  refine ⟨⟨n,r⟩,RawCircuit.encode_length_le w _ _ l r,fun x u t => ?_⟩
  have agree (i : ℕ) (h : i<w) : x.toArray[i]?=some (atBit x i) := by
    have b : i<x.length := h.trans_eq t.symm
    simp [atBit,b]
  obtain ⟨v,y,_,_,q⟩ := BoolFormula.evalAux?_compileRaw w a (atBit x)
    x.toArray (by simpa using t) agree e.1
  rw [RawCircuit.eval?,ite_eq_right (by simpa using n)]
  simp only [y,t,l]
  rw [←e.2 _ u]
  exact q

def charge (w n : ℕ) := price w (7*n-6)
theorem fit (w : ℕ) (p : 0<w) (S : Finset Bits) (f : Bits → Bool) (h : ∀ x∈S, x.length=w)
    (b : S.card≤K) (c : 0<K) :
    ∃ C : RawCircuit, C.WellFormed w ∧ C.encode.length≤charge w K ∧
    ∀ x∈S, C.eval? x=some (f x) := by
  have t : ∃ a, fits w S f a ∧ a.size≤7*K-6 := by
    by_cases s : S.Nonempty
    · obtain ⟨q,v,r⟩ := tree f h s b
      exact ⟨q,v,by omega⟩
    rw [Finset.not_nonempty_iff_eq_empty.mp s]
    exact ⟨.fls,by simp [fits,BoolFormula.vars],by change 1≤_;omega⟩
  obtain ⟨a,e,u⟩ := t
  obtain ⟨j,k,v⟩ := compiled p f e
  exact ⟨_,j,k.trans (mono u),fun x y => v _ y (h x y)⟩
end
end KnotRoundTrip.Next.Coast.Table
