import ThirdFields
import ThirdWires

/-! Seven gates appended to an existing common pool. Two output
tags, four letter bits, the upstream result and the stage flag are
all paid by their original absolute indices. -/
namespace CoastlineQ.NativeJoin
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next.Coast.Native
open scoped Classical
noncomputable section

def finish (C : RawCircuit) (w h g : ℕ) : RawCircuit :=
  let s := width w+C.length
  C ++ [invGate (7*w+2) (7*w+3),invGate (7*w+4) (7*w+5),
    permit (5*w) s,permit (6*w+1) (s+1),cap (s+2) (s+3),
    permit g (s+4),cap h (s+5)]

theorem cost (C : RawCircuit) (w h g : ℕ) :
    (finish C w h g).encode.length=C.encode.length+81*w+6*C.length+h+g+108 := by
  simp only [finish,width,RawCircuit.encode,List.length_append,List.length_cons,List.length_nil,
    List.flatMap_append,List.flatMap_cons,List.flatMap_nil,RawGate.encode,NatCode.encode,
    List.length_replicate,invGate,permit,cap]
  omega

theorem inc {x : List Bool} {C : RawCircuit} {n : ℕ} (h : x.length+C.length=n) (g : RawGate) :
    x.length+(C++[g]).length=n+1 := by
  rw [List.length_append,←Nat.add_assoc,h];rfl

theorem logic {C : RawCircuit} {w h g : ℕ} {x : Bits} {a : Loc} {v : Ink}
    (l : x.length=width w) (ok : C.TopologicallyWellFormed (width w))
    (H : h<width w+C.length) (G : g<width w+C.length) (bits : fields w x a v) :
    (finish C w h g).eval? x=some (pin C h x && (!pin C g x || safePair a v)) := by
  obtain ⟨a₀,a₁,b₀,b₁,b₂,b₃⟩ := bits
  let s := width w+C.length
  have pool : C.TopologicallyWellFormed x.length := by rw [l];exact ok
  have flag := from_pool pool (i:=g) (by rw [l];exact G)
  have core := from_pool pool (i:=h) (by rw [l];exact H)
  have s₀ : x.length+C.length=s := by rw [l]
  obtain ⟨p₀,q₀⟩ := negative (original_bit pool b₀) (original_bit pool b₁)
  rw [s₀] at q₀
  have s₁ := inc s₀ (invGate (7*w+2) (7*w+3))
  obtain ⟨p₁,q₁⟩ := negative (p₀ (original_bit pool b₂)) (p₀ (original_bit pool b₃))
  rw [s₁] at q₁
  have s₂ := inc s₁ (invGate (7*w+4) (7*w+5))
  obtain ⟨p₂,q₂⟩ := allow (p₁ (p₀ (original_bit pool a₀))) (p₁ q₀)
  rw [s₂] at q₂
  have s₃ := inc s₂ (permit (5*w) s)
  obtain ⟨p₃,q₃⟩ := allow (p₂ (p₁ (p₀ (original_bit pool a₁)))) (p₂ q₁)
  rw [s₃] at q₃
  have s₄ := inc s₃ (permit (6*w+1) (s+1))
  obtain ⟨p₄,q₄⟩ := requireBoth (p₃ q₂) q₃
  rw [s₄,decode,decode] at q₄
  have s₅ := inc s₄ (cap (s+2) (s+3))
  obtain ⟨p₅,q₅⟩ := allow (p₄ (p₃ (p₂ (p₁ (p₀ flag))))) q₄
  rw [s₅] at q₅
  obtain ⟨_,q₆⟩ := requireBoth (p₅ (p₄ (p₃ (p₂ (p₁ (p₀ core)))))) q₅
  have out := output q₆
  simp only [List.append_assoc,List.cons_append,List.nil_append] at out
  exact out

variable (D : TMDesc) (w : ℕ) (C : RawCircuit) (h g : ℕ) (on : Stage D.toTM.Q)

structure Layout : Prop where
  valid : C.TopologicallyWellFormed (width w)
  left : h<width w+C.length
  right : g<width w+C.length
  common : ∀ t m (a : Loc) (v : Ink), pin C g (query D w t m a v)=on t m

theorem computes (layout : Layout D w C h g on) :
    invariantOfCode (k:=2) D w (finish C w h g)=late (arm D w C h) on := by
  funext t m a v
  have e := logic (fixed m a v) layout.valid layout.left layout.right (get D w t m a v)
  rw [layout.common] at e
  change ((finish C w h g).eval? (query D w t m a v)).getD false=_
  rw [e]
  rfl

theorem guard (c : Cfg 1 D.toTM.Q) (d : ℕ) (state : ℕ → Option D.toTM.Q)
    (p : Bits) (layout : Layout D w C h g on)
    (source : Source D.toTM c d (arm D w C h) on)
    (bill : C.encode.length+81*w+6*C.length+h+g+108≤p.length^3) :
    RawCircuit.decode? (finish C w h g).encode=some (finish C w h g) ∧
    accepts D w c d state 2 p (finish C w h g) := by
  refine ⟨(RawCircuit.decode?_eq_some_iff_internal _ _).mpr rfl,?_,?_⟩
  · rw [cost];exact bill
  · intro row _
    rw [computes D w C h g on layout,testTrialBits]
    split
    · rfl
    · exact every_trial source _

end
end CoastlineQ.NativeJoin
#print axioms CoastlineQ.NativeJoin.cost
#print axioms CoastlineQ.NativeJoin.logic
#print axioms CoastlineQ.NativeJoin.guard
