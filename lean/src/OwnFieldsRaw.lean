import OwnDecoder

/-! Field positions before circuit construction. The price for an
original input wire is zero gates, including a nonzero absolute index.
Its unary reference is charged when the circuit is serialized. -/
namespace CoastlineQ.Own.Bus
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next.Coast.Native
open scoped Classical
noncomputable section
variable {X : Type} {S : Inputs X} {C : RawCircuit} {w j : ℕ}

theorem digit (n : ℕ) (l : j<w) :
    (Nat.toBits w n)[w-1-j]?=some (decide (n/2^j%2=1)) := by
  induction w with
  | zero => omega
  | succ k ih =>
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ l) with h|rfl
    · rw [Nat.toBits,show k+1-1-j=(k-1-j)+1 by omega,List.getElem?_cons_succ]
      exact ih h
    rw [Nat.toBits,show j+1-1-j=0 by omega]
    simp
    apply Bool.eq_iff_iff.mpr
    simp

def Block (S : Inputs X) (off : ℕ) (f : X → Bits) :=
  ∀ x, ∃ pre suf, S.bits x=pre ++ f x ++ suf ∧ off=pre.length

theorem slice {off i : ℕ} {P : X → Prop} {f : X → Bits}
    (top : C.TopologicallyWellFormed S.w) (loc : Block S off f) (bound : off+i<S.w)
    (read : ∀ x, (f x)[i]?=some (decide (P x))) : Has S C P := by
  apply input top bound
  intro x
  obtain ⟨p,s,e,rfl⟩ := loc x
  have small := (List.getElem?_eq_some_iff.mp (read x)).choose
  rw [e,List.getElem?_append_left (by rw [List.length_append];omega),
    List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
  exact read x

theorem same_decision {p q : Prop} {d : Decidable p} {e : Decidable q}
    (a : p↔q) : @decide p d = @decide q e := by
  obtain rfl := propext a
  rw [Subsingleton.elim d e]

theorem raw {off : ℕ} {v : X → ℕ} (top : C.TopologicallyWellFormed S.w)
    (loc : Block S off (fun x => Nat.toBits w (v x))) (size : off+w≤S.w)
    (bound : ∀ x, v x<2^w) : Field S C w v := by
  refine ⟨bound,fun i l => ?_⟩
  refine slice (i:=w-1-i) top loc (by omega) (fun x => ?_)
  rw [digit _ l]
  apply congrArg some
  apply same_decision
  rfl

variable (D : TMDesc) (w : ℕ)
structure Reading where
  t : ℕ
  m : Meta D.toTM.Q
  a : Addr
  v : Ink
  bound : NativeFits w t m a

def panel : Inputs (Reading D w) where
  w := width w
  bits x := query D w x.t x.m x.a x.v
  size _ := fixed _ _ _
  live := by unfold width;omega

abbrev first := Reading.t (D:=D) (w:=w)
def idNo (x : Reading D w) := x.m.state.val
def inNo (x : Reading D w) := x.m.inputHead
def workNo (x : Reading D w) := x.m.workHead
def outNo (x : Reading D w) := x.m.outHead
def addrNo (i : Fin 2) (x : Reading D w) := index (x.a i)

variable {D w}

theorem time (top : C.TopologicallyWellFormed (width w)) :
    Field (panel D w) C w (first D w) := by
  apply raw (off:=0) top _ (by change 0+w≤width w;unfold width;omega) (fun x => x.bound.1)
  intro x
  refine ⟨[],Nat.toBits w x.m.state.val ++ Nat.toBits w x.m.inputHead ++
    Nat.toBits w x.m.workHead ++ Nat.toBits w x.m.outHead ++
    (keepAddressBits w (x.a 0) ++ keepAddressBits w (x.a 1)) ++
    (initialValueBits (x.v 0) ++ initialValueBits (x.v 1)),?_,rfl⟩
  simp only [panel,first,format,typedInvHeader,List.nil_append,List.append_assoc]

theorem state (top : C.TopologicallyWellFormed (width w)) (fit : D.w<w) :
    Field (panel D w) C w (idNo D w) := by
  have bound (x : Reading D w) : idNo D w x<2^w :=
    lt_of_le_of_lt (Nat.le_of_lt_succ x.m.state.isLt) (Nat.pow_lt_pow_right (by decide) fit)
  apply raw (off:=w) top _ (by change w+w≤width w;unfold width;omega) bound
  intro x
  refine ⟨Nat.toBits w x.t,Nat.toBits w x.m.inputHead ++
    Nat.toBits w x.m.workHead ++ Nat.toBits w x.m.outHead ++
    (keepAddressBits w (x.a 0) ++ keepAddressBits w (x.a 1)) ++
    (initialValueBits (x.v 0) ++ initialValueBits (x.v 1)),?_,(Nat.length_toBits ..).symm⟩
  simp only [panel,idNo,format,typedInvHeader,List.append_assoc]

theorem inp (top : C.TopologicallyWellFormed (width w)) :
    Field (panel D w) C w (inNo D w) := by
  apply raw (off:=2*w) top _ (by change 2*w+w≤width w;unfold width;omega) (fun x => x.bound.2.1)
  intro x
  refine ⟨Nat.toBits w x.t ++ Nat.toBits w x.m.state.val,
    Nat.toBits w x.m.workHead ++ Nat.toBits w x.m.outHead ++
    (keepAddressBits w (x.a 0) ++ keepAddressBits w (x.a 1)) ++
    (initialValueBits (x.v 0) ++ initialValueBits (x.v 1)),?_,?_⟩
  · simp only [panel,inNo,format,typedInvHeader,List.append_assoc]
  simp only [List.length_append,Nat.length_toBits];omega

theorem work (top : C.TopologicallyWellFormed (width w)) :
    Field (panel D w) C w (workNo D w) := by
  apply raw (off:=3*w) top _ (by change 3*w+w≤width w;unfold width;omega) (fun x => x.bound.2.2.1)
  intro x
  refine ⟨Nat.toBits w x.t ++ Nat.toBits w x.m.state.val ++ Nat.toBits w x.m.inputHead,
    Nat.toBits w x.m.outHead ++
    (keepAddressBits w (x.a 0) ++ keepAddressBits w (x.a 1)) ++
    (initialValueBits (x.v 0) ++ initialValueBits (x.v 1)),?_,?_⟩
  · simp only [panel,workNo,format,typedInvHeader,List.append_assoc]
  simp only [List.length_append,Nat.length_toBits];omega

theorem out (top : C.TopologicallyWellFormed (width w)) :
    Field (panel D w) C w (outNo D w) := by
  apply raw (off:=4*w) top _ (by change 4*w+w≤width w;unfold width;omega) (fun x => x.bound.2.2.2.1)
  intro x
  refine ⟨Nat.toBits w x.t ++ Nat.toBits w x.m.state.val ++ Nat.toBits w x.m.inputHead ++
    Nat.toBits w x.m.workHead,
    (keepAddressBits w (x.a 0) ++ keepAddressBits w (x.a 1)) ++
    (initialValueBits (x.v 0) ++ initialValueBits (x.v 1)),?_,?_⟩
  · simp only [panel,outNo,format,typedInvHeader,List.append_assoc]
  simp only [List.length_append,Nat.length_toBits];omega

end
end CoastlineQ.Own.Bus
#print axioms CoastlineQ.Own.Bus.raw
#print axioms CoastlineQ.Own.Bus.state
#print axioms CoastlineQ.Own.Bus.out
