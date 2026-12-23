import OwnCompile

/-! A shared-circuit construction on the original absolute wire
numbers. Every extension has a simultaneous price and a proof for
every value in the input domain. No advice table is supplied as
additional inputs. -/
namespace CoastlineQ.Own.Bus
open Complexity Complexity.CircuitCode
open NativeJoin (stores)
open scoped Classical
noncomputable section

structure Inputs (X : Type) where
  w : ℕ
  bits : X → List Bool
  size : ∀ x, (bits x).length=w
  live : 0<w

variable {X : Type} {S : Inputs X} {C D E : RawCircuit}
    {n m : ℕ} {P Q R : X → Prop}

def Has (S : Inputs X) (C : RawCircuit) (P : X → Prop) :=
  ∃ i, i<S.w+C.length ∧ ∀ x, stores C (S.bits x) i (decide (P x))

structure More (S : Inputs X) (C D : RawCircuit) (n : ℕ) : Prop where
  top : D.TopologicallyWellFormed S.w
  fee : D.length≤C.length+n
  keep : ∀ {P}, Has S C P → Has S D P

theorem More.refl (S : Inputs X) (h : C.TopologicallyWellFormed S.w) : More S C C 0 :=
  ⟨h,le_rfl,fun v => v⟩

theorem More.trans (a : More S C D n) (b : More S D E m) : More S C E (n+m) :=
  ⟨b.top,by have := a.fee;have := b.fee;omega,fun p => b.keep (a.keep p)⟩

theorem More.le (a : More S C D n) (l : n≤m) : More S C D m :=
  ⟨a.top,a.fee.trans (Nat.add_le_add_left l _),a.keep⟩

theorem Has.change (a : Has S C P) (h : ∀ x, P x ↔ Q x) : Has S C Q :=
  (funext (fun x => propext (h x)) : P=Q) ▸ a

theorem input {i : ℕ} (top : C.TopologicallyWellFormed S.w) (l : i<S.w)
    (h : ∀ x, (S.bits x)[i]?=some (decide (P x))) : Has S C P := by
  refine ⟨i,by omega,fun x => ?_⟩
  exact NativeJoin.original_bit (by rw [S.size];exact top) (h x)

theorem has_first (S : Inputs X) (top : C.TopologicallyWellFormed S.w) :
    ∃ P, Has S C P := by
  refine ⟨fun x => ((S.bits x)[0]?).getD false=true,input top S.live ?_⟩
  intro x
  have l : 0<(S.bits x).length := by rw [S.size];exact S.live
  simp [l]

theorem gate (c : C.TopologicallyWellFormed S.w) (a : Has S C P) (b : Has S C Q)
    (op : AndOrOp) (l r : Bool)
    (truth : ∀ x, (RawGate.mk op 0 0 l r).eval (decide (P x)) (decide (Q x))=decide (R x)) :
    ∃ D, More S C D 1 ∧ Has S D R := by
  obtain ⟨i,u,v⟩ := a
  obtain ⟨j,t,h⟩ := b
  let g : RawGate := ⟨op,i,j,l,r⟩
  have run (x) := NativeJoin.push op l r (v x) (h x)
  refine ⟨C++[g],⟨?_,by simp,?_⟩,S.w+C.length,by simp,?_⟩
  · rw [RawCircuit.topologicallyWellFormed_append_internal,RawCircuit.topologicallyWellFormed_cons]
    exact ⟨c,⟨u,t⟩,fun i => Fin.elim0 i⟩
  · rintro F ⟨k,f,y⟩
    exact ⟨k,by rw [List.length_append];omega,fun x => (run x).1 (y x)⟩
  intro x
  rw [←truth,←S.size x]
  exact (run x).2

def Calc (S : Inputs X) (C : RawCircuit) (n : ℕ) (P : X → Prop) :=
  ∀ D k, More S C D k → ∃ E, More S D E n ∧ Has S E P

theorem Has.calc (p : Has S C P) : Calc S C 0 P :=
  fun D _ f => ⟨D,More.refl S f.top,f.keep p⟩

theorem Calc.make (p : Calc S C n P) (t : C.TopologicallyWellFormed S.w) :
    ∃ D, More S C D n ∧ Has S D P := p C 0 (More.refl S t)

theorem Calc.adjust (p : Calc S C n P) (l : n≤m) (e : ∀ x, P x ↔ Q x) : Calc S C m Q := by
  intro D k f
  obtain ⟨E,g,u⟩ := p D k f
  exact ⟨E,g.le l,u.change e⟩

theorem Calc.raise (p : Calc S C n P) (l : n≤m) : Calc S C m P := p.adjust l (fun _ => Iff.rfl)

theorem Calc.after (p : Calc S C n P) (d : More S C D m) : Calc S D n P :=
  fun _ _ e => p _ _ (d.trans e)

theorem Calc.pair (p : Calc S C n P) (q : Calc S C m Q)
    (op : AndOrOp) (l r : Bool)
    (truth : ∀ x, (RawGate.mk op 0 0 l r).eval (decide (P x)) (decide (Q x))=decide (R x)) :
    Calc S C (n+m+1) R := by
  intro D k e
  obtain ⟨F,d,x⟩ := p D k e
  obtain ⟨G,h,y⟩ := q _ _ (e.trans d)
  obtain ⟨H,w,u⟩ := gate h.top (h.keep x) y op l r truth
  exact ⟨H,(d.trans h).trans w,u⟩

theorem Calc.and (p : Calc S C n P) (q : Calc S C m Q) :
    Calc S C (n+m+1) (fun x => P x ∧ Q x) :=
  p.pair q .and false false (by intro x;simp [RawGate.eval])

theorem Calc.or (p : Calc S C n P) (q : Calc S C m Q) :
    Calc S C (n+m+1) (fun x => P x ∨ Q x) :=
  p.pair q .or false false (by intro x;simp [RawGate.eval])

theorem Calc.imp (p : Calc S C n P) (q : Calc S C m Q) :
    Calc S C (n+m+1) (fun x => P x → Q x) :=
  p.pair q .or true false (by
    intro x;by_cases h : P x <;> simp [RawGate.eval,h])

theorem Calc.neg (p : Calc S C n P) : Calc S C (n+1) (fun x => ¬P x) := by
  intro D k e
  obtain ⟨F,d,x⟩ := p D k e
  obtain ⟨H,w,u⟩ := gate (R:=fun t => ¬P t) d.top x x .or true true
    (by intro t;simp [RawGate.eval])
  exact ⟨H,d.trans w,u⟩

theorem constant (S : Inputs X) (C : RawCircuit) (p : Prop) : Calc S C 1 (fun _ => p) := by
  intro D k e
  obtain ⟨P,h⟩ := has_first S e.top
  by_cases v : p
  · exact gate e.top h h .or false true (by intro x;by_cases y : P x <;> simp [RawGate.eval,v,y])
  exact gate e.top h h .and false true (by intro x;by_cases y : P x <;> simp [RawGate.eval,v,y])

theorem output (t : C.TopologicallyWellFormed S.w) (p : Has S C P) :
    ∃ D : RawCircuit, D.WellFormed S.w ∧ D.length=C.length+1 ∧
       ∀ x, D.eval? (S.bits x)=some (decide (P x)) := by
  obtain ⟨i,u,v⟩ := p
  let g : RawGate := ⟨.or,i,i,false,false⟩
  refine ⟨C++[g],⟨by simp,?_⟩,by simp,fun x => NativeJoin.output ?_⟩
  · rw [RawCircuit.topologicallyWellFormed_append_internal,RawCircuit.topologicallyWellFormed_cons]
    exact ⟨t,⟨u,u⟩,fun i => Fin.elim0 i⟩
  have h := (NativeJoin.push .or false false (v x) (v x)).2
  simpa [g,RawGate.eval] using h

end
end CoastlineQ.Own.Bus
#print axioms CoastlineQ.Own.Bus.gate
#print axioms CoastlineQ.Own.Bus.Calc.pair
#print axioms CoastlineQ.Own.Bus.output
