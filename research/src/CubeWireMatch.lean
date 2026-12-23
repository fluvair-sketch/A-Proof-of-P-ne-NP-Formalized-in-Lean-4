import CubeLinearExact

/-! Append an actual literal-by-literal comparison to a raw circuit.
Changing an expected bit changes just its negation flag. Wire numbers,
gate count, and encoded length do not depend on the selected address. -/
namespace KnotRoundTrip.Next.Saturation.Wire
open Complexity Complexity.CircuitCode CoastlineQ
open NativeJoin (stores extendsPins)
open scoped Classical
noncomputable section
variable {W₀ s i : ℕ} {B C : RawCircuit} {x y : W} {v b : Bool}

def gate (s i : ℕ) (b : Bool) : RawGate := ⟨.and,s,i,false,!b⟩
def chain (s i : ℕ) : W → RawCircuit
  | [] => []
  | b::y => gate s i b :: chain (s+1) (i+1) y

theorem length (s i : ℕ) (y : W) : (chain s i y).length=y.length := by
  induction y generalizing s i with
  | nil => rfl
  | cons a y ih => rw [chain,List.length_cons,List.length_cons,ih]

theorem top_of_pin (h : stores B x i v) : B.TopologicallyWellFormed x.length := by
  obtain ⟨a,e,_⟩ := h
  have k := (RawCircuit.evalAux?_isSome_iff B x.toArray).mp
    (Option.isSome_iff_exists.mpr ⟨a,e⟩)
  simpa only [List.size_toArray] using k

theorem one (h : stores B x s v) (k : x[i]?=some b) (a : Bool) :
    extendsPins B (B++[gate s i a]) x ∧
    stores (B++[gate s i a]) x (x.length+B.length) (v && (b==a)) := by
  have g := NativeJoin.push .and false (!a) h (NativeJoin.original_bit (top_of_pin h) k)
  cases a <;> cases b <;> cases v <;> exact g

theorem run (h : stores B x s v) (pos : x.length+B.length=s+1)
    (space : i+y.length≤x.length) :
    extendsPins B (B++chain s i y) x ∧
    ∃ out, stores (B++chain s i y) x (s+y.length) out ∧
      (out=true ↔ v=true ∧ (x.drop i).take y.length=y) := by
  induction y generalizing B s i v with
  | nil =>
    simp only [chain,List.append_nil,List.length_nil,Nat.add_zero,List.take_zero]
    exact ⟨fun p => p,v,h,by simp⟩
  | cons a y ih =>
    rw [List.length_cons] at space
    have low : i<x.length := by omega
    obtain ⟨hold,next⟩ := one h (List.getElem?_eq_getElem low) a
    rw [pos] at next
    obtain ⟨keep,out,endAt,read⟩ := ih next (by simp;omega) (i:=i+1) (by omega)
    rw [chain,List.append_cons,List.length_cons,show s+(y.length+1)=s+1+y.length by omega]
    refine ⟨fun p => keep (hold p),out,endAt,?_⟩
    rw [read,Bool.and_eq_true,beq_iff_eq,List.drop_eq_getElem_cons low,List.take_succ_cons,
      List.cons.injEq,and_assoc]

def seed : RawGate := ⟨.or,0,0,false,true⟩
def finish (w : ℕ) (C : RawCircuit) (y : W) : RawGate :=
  ⟨.and,w+C.length-1,w+C.length+y.length,false,true⟩
def circuit (w : ℕ) (C : RawCircuit) (y : W) : RawCircuit :=
  C++[seed]++chain (w+C.length) 0 y++[finish w C y]

theorem size (w : ℕ) (C : RawCircuit) (y : W) :
    (circuit w C y).length=C.length+1+y.length+1 := by simp [circuit,length];omega

theorem seed_at (h : C.TopologicallyWellFormed x.length) (pos : 0<x.length) :
    extendsPins C (C++[seed]) x ∧ stores (C++[seed]) x (x.length+C.length) true := by
  have bit := NativeJoin.original_bit h (List.getElem?_eq_getElem pos)
  have g := NativeJoin.push .or false true bit bit
  have same : seed.eval x[0] x[0]=true := by cases x[0] <;> rfl
  exact ⟨g.1,same ▸ (show stores (C++[seed]) x (x.length+C.length) (seed.eval x[0] x[0]) from g.2)⟩

theorem base_pin (h : C.WellFormed x.length) :
    stores C x (x.length+C.length-1) (Quant.Binary.observe C x) := by
  have l := List.length_pos_iff.mpr h.1
  have b := NativeJoin.from_pool h.2 (show x.length+C.length-1<x.length+C.length by omega)
  have nz : C.isEmpty=false := List.isEmpty_eq_false_iff.mpr h.1
  simp only [Quant.Binary.observe,RawCircuit.eval?,nz,Bool.false_eq_true,ite_false]
  exact b

end
end KnotRoundTrip.Next.Saturation.Wire
