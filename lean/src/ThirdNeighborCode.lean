import ThirdNeighbor

/-! One constant wire and a single comparison of the parity of
the state and the input address. The printed bits do not depend
on the machine's answer on the empty input. -/
namespace CoastlineQ.Neighbor
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next.Coast.Native NativeJoin
open scoped Classical
noncomputable section

def pool (w : ℕ) : RawCircuit := [permit 0 0,permit (2*w-1) (3*w-1)]
def code (w : ℕ) := finish (pool w) w (width w+1) (width w)

theorem pointer (D : TMDesc) {w : ℕ} (pos : 0<w) (t : ℕ)
    (m : Meta D.toTM.Q) (a : Loc) (v : NativeJoin.Ink) :
    (query D w t m a v)[3*w-1]?=some (m.inputHead%2 == 1) := by
  rw [format,typedInvHeader]
  simp only [List.append_assoc]
  rw [index_right _ _ _ (2*w-1) (by rw [Nat.length_toBits];omega),
    index_right _ _ _ (w-1) (by rw [Nat.length_toBits];omega),
    List.getElem?_append_left (by rw [Nat.length_toBits];omega)]
  cases w with
  | zero => omega
  | succ w => exact lastDigit w _

theorem observe {C : RawCircuit} {i : ℕ} {b : Bool} {x : Bits}
    (h : stores C x i b) : pin C i x=b := by
  obtain ⟨s,v,p⟩ := h
  simp [pin,v,p]

theorem both (D : TMDesc) {w : ℕ} (pos : 0<w) (t : ℕ)
    (m : Meta D.toTM.Q) (a : Loc) (v : NativeJoin.Ink) :
    pin (pool w) (width w) (query D w t m a v)=true ∧
    pin (pool w) (width w+1) (query D w t m a v)=checkBit D m := by
  let z := query D w t m a v
  have l : z.length=width w := fixed m a v
  have valid : RawCircuit.TopologicallyWellFormed z.length [] := by
    intro i;exact Fin.elim0 i
  have long : 0<z.length := by rw [l,width];omega
  have initial := original_bit valid (List.getElem?_eq_getElem long)
  obtain ⟨p₀,q₀⟩ := allow initial initial
  have one (b : Bool) : (!b || b)=true := by cases b <;> decide
  simp only [List.length_nil,Nat.add_zero,l,one] at q₀
  obtain ⟨p₁,q₁⟩ := allow (p₀ (original_bit valid (state_bit D pos t m a v)))
    (p₀ (original_bit valid (pointer D pos t m a v)))
  change stores (pool w) z (z.length+1) (checkBit D m) at q₁
  rw [l] at q₁
  exact ⟨observe (p₁ q₀),observe q₁⟩

theorem layout (D : TMDesc) {w : ℕ} (p : 0<w) :
    Layout D w (pool w) (width w+1) (width w) (always D) := by
  have l : (pool w).length=2 := rfl
  refine ⟨?_,by omega,by omega,fun t m a v => (both D p t m a v).1⟩
  intro i
  have z : i.val=0 ∨ i.val=1 := by have small : i.val<2 := i.isLt;omega
  rcases z with g|g
  · have e : i=⟨0,by rw [l];decide⟩ := Fin.ext g
    rw [e]
    change 0<width w+0 ∧ 0<width w+0
    unfold width;omega
  · have e : i=⟨1,by rw [l];decide⟩ := Fin.ext g
    rw [e]
    change 2*w-1<width w+1 ∧ 3*w-1<width w+1
    unfold width;omega

theorem price {w : ℕ} (p : 0<w) : (code w).encode.length=100*w+144 := by
  rw [code,cost]
  simp only [pool,width,RawCircuit.encode,List.length_append,List.length_cons,
    List.length_nil,List.flatMap_cons,List.flatMap_nil,RawGate.encode,NatCode.encode,
    List.length_replicate,permit]
  omega

theorem complete {w : ℕ} (pos : 0<w) (packet : Bits)
    (paid : 100*w+144≤packet.length^3) (d : ℕ) (state : ℕ → Option (machine false).Q) :
    RawCircuit.decode? (code w).encode=some (code w) ∧
    accepts (desc false) w (start false) d state 2 packet (code w) := by
  apply guard _ _ _ _ _ _ _ _ _ _ (layout (desc false) pos)
  · have e : arm (desc false) w (pool w) (width w+1)=upstream (desc false) := by
      funext t m a v
      exact (both _ pos t m a v).2
    rw [e]
    exact protect d
  · rw [←cost,←code,price pos]
    exact paid

end
end CoastlineQ.Neighbor
#print axioms CoastlineQ.Neighbor.pointer
#print axioms CoastlineQ.Neighbor.both
#print axioms CoastlineQ.Neighbor.complete
