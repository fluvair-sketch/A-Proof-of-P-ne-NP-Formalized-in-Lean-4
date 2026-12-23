import PivotWitness

/-! Re-encode the same positive write with the two physical heads
as the targeted cells, in either order. The four entries now have
only two distinct addresses. Both original ordered tests occur. -/
namespace KnotRoundTrip.Next.Shore.Pivot
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open Coast.Native
open CoastlineQ.Quant
open CoastlineQ.Quant.Tickets (two)
open CoastlineQ.NativeJoin (prior_at heads_available Old heads letters)
open Verdict (pack rule)
open PNPBlueprint.FixedAlternation.NativeSafety (uniformCompactDomain_own fixedNativeDesc)
open scoped Classical
noncomputable section
variable {k pad j t H : ℕ} {D : TM k} {P : Packet} {r y c : Bits}
  {m : Meta P.D.toTM.Q} {a : Addr} {v : Old} {C : RawCircuit}
variable {F : Verdict.Rule P.D.toTM} {b : Bool}
open CoastlineQ.NativeJoin (Loc)

def targets {Q : Type} (m : Meta Q) (b : Bool) : Addr :=
  if b then CoastlineQ.Quant.Tickets.target m.workHead else heads m
def olds (v : Old) (b : Bool) : Old
  | .inl i => v (.inr (if b then decide (i=0) else decide (i≠0)))
  | .inr j => v (.inr j)

theorem diff {Q : Type} (m : Meta Q) : targets m false≠targets m true := by
  intro h
  have t : Writable.work m.workHead=.out 1 := congrFun h 0
  contradiction

theorem distinct {Q : Type} (m : Meta Q) (b : Bool) : distinctB (targets m b)=true := by
  cases b
  · apply (distinctB_correct _).mpr
    intro i j g
    fin_cases i <;> fin_cases j <;> first | rfl | contradiction
  exact CoastlineQ.Quant.Tickets.distinct _

theorem describes {Q : Type} {m : Meta Q} (h : m.outHead=1) (v : Old) (b : Bool)
    (i : Fin 2 ⊕ Bool) :
    (extendAddr m (targets m b) i=.work m.workHead ∧ olds v b i=v (.inr false)) ∨
    (extendAddr m (targets m b) i=.out 1 ∧ olds v b i=v (.inr true)) := by
  rcases i with i|j
  · cases b <;> fin_cases i <;> first | exact .inl ⟨rfl,rfl⟩ | exact .inr ⟨rfl,rfl⟩ |
      exact .inr ⟨congrArg Writable.out h,rfl⟩
  cases j
  · exact .inl ⟨rfl,rfl⟩
  exact .inr ⟨congrArg Writable.out h,rfl⟩

theorem coherent {Q : Type} {m : Meta Q} (h : m.outHead=1) (v : Old) (b : Bool) :
    consistentB (extendAddr m (targets m b)) (olds v b)=true := by
  apply (consistentB_correct _ _).mpr
  intro i j eq
  rcases describes h v b i with ⟨a,c⟩|⟨a,c⟩ <;>
    rcases describes h v b j with ⟨x,y⟩|⟨x,y⟩ <;>
    rw [a,x] at eq <;> first | contradiction | exact c.trans y.symm

def dual (P : Packet) (t : ℕ) (m : Meta P.D.toTM.Q) (v : Old) (C : RawCircuit) :=
  (C.eval? (left P t m v)).getD false=true ∧ (C.eval? (right P t m v)).getD false=true
theorem paired (h : m.outHead=1) (b : Bool) :
    CoastlineQ.NativeJoin.prior (bit P C) t m (targets m b) (olds v b)=true ↔
    dual P t m v C := by
  constructor
  · intro p
    have x : ∃ i, targets m b i=.out 1 ∧ olds v b (.inl i)=v (.inr true) := by
      cases b
      · exact ⟨1,congrArg Writable.out h,rfl⟩
      exact ⟨0,rfl,rfl⟩
    obtain ⟨i,u,y⟩ := x
    have z := (CoastlineQ.Quant.Tickets.extract p u).1
    rw [y] at z
    exact ⟨heads_available p,z⟩
  rintro ⟨l,r⟩
  have x : CoastlineQ.Quant.Tickets.pairOK (bit P C) t m (.work m.workHead) (.out 1)
      (v (.inr false)) (v (.inr true)) := by
    rw [←congrArg Writable.out h]
    exact l
  apply CoastlineQ.Quant.Tickets.build
  intro i j _ ne
  rcases describes h v b i with ⟨a,c⟩|⟨a,c⟩ <;>
    rcases describes h v b j with ⟨s,y⟩|⟨s,y⟩ <;>
    rw [a,c,s,y] <;> first | exact (ne (a.trans s.symm)).elim | exact x | exact r

theorem echo (w : Triple P F H r t m a v) (b : Bool) :
    ∃ z∈CoastlineQ.Quant.rows P, z.take (2+5*P.w)=r.take (2+5*P.w) ∧
      Triple P F H z t m (targets m b) (olds v b) := by
  have u := (Early.oldFits (P:=P) w.decoded).2
  have bound : NativeFits P.w t m (targets m b) := by
    cases b
    · exact u
    refine ⟨u.1,u.2.1,u.2.2.1,u.2.2.2.1,?_⟩
    intro i
    fin_cases i
    · change 1≤2^P.w-1
      have h := u.2.2.2.1
      have o := w.head
      omega
    exact u.2.2.2.2 0
  obtain ⟨z,l,q,d⟩ := Stop.recode_prefix w.decoded (targets m b) (olds v b) bound.2.2.2.2
  have s := w.step.2.1
  refine ⟨z,l,q,w.later,d,⟨⟨z,l,d⟩,⟨s.1,s.2.1,distinct m b,coherent w.head v b⟩,
    w.step.2.2⟩,w.who,w.head,?_,w.outside,w.absentL,w.absentR,w.split⟩
  obtain ⟨i,a₀,d₀⟩ := (dangerB_correct _ _).mp w.danger
  have y : v (.inl i)=v (.inr true) :=
    ((consistentB_correct _ _).mp s.2.2.2) _ _ (by simp only [extendAddr,a₀,w.head])
  unfold Staged.contents at d₀
  rw [a₀,y] at d₀
  apply (dangerB_correct _ _).mpr
  cases b
  · refine ⟨1,congrArg Writable.out w.head,?_⟩
    unfold Staged.contents
    rw [show targets m false 1=Writable.out 1 from congrArg Writable.out w.head]
    exact d₀
  exact ⟨0,rfl,d₀⟩

end
end KnotRoundTrip.Next.Shore.Pivot
