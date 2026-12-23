import PivotForced

/-! The same three distinct bit strings are forced across all
contenders. Both old inputs are outside the true timed probes. -/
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

theorem opposite
    (dec : decodeTrialBits P.w P.state r=some (.closure t m a v))
    (one : m.outHead=1) (fit : P.D.w<P.w) :
    NativeFits P.w t m (CoastlineQ.Quant.Tickets.target m.workHead) ∧
    left P t m v≠right P t m v := by
  have u := (Early.oldFits (P:=P) dec).2
  have q : NativeFits P.w t m (CoastlineQ.Quant.Tickets.target m.workHead) := by
    refine ⟨u.1,u.2.1,u.2.2.1,u.2.2.2.1,?_⟩
    intro i
    fin_cases i
    · change 1≤2^P.w-1
      have h := u.2.2.2.1
      omega
    exact u.2.2.2.2 0
  refine ⟨q,fun e => ?_⟩
  have eq := (Coast.Native.injective fit u q e).2.2.1
  have impossible : Writable.work m.workHead=.out 1 := congrFun eq 0
  contradiction

def seen (P : Packet) (s : Bits) :=
  ∃ j f b u, probeExact P.D.toTM j P.cfg=some f ∧ NativeFits P.w j (viewMeta f) b ∧
    query P.D P.w j (viewMeta f) b u=s
theorem dark (fit : P.D.w<P.w) (x : NativeFits P.w t m a)
    (h : m≠Cut.states P t) (u : Ink) : ¬seen P (query P.D P.w t m a u) := by
  rintro ⟨j,f,b,z,p,l,q⟩
  obtain ⟨e,y,_⟩ := Coast.Native.injective fit x l q.symm
  subst j
  have path := (probeExact_iff _ _ _ _).mp p
  have g : Cut.frame P t=f := Elevator.Third.sim _ path
  exact h (y.trans (congrArg viewMeta g.symm))

structure Triple (P : Packet) (F : Verdict.Rule P.D.toTM) (H : ℕ) (r : Bits)
    (t : ℕ) (m : Meta P.D.toTM.Q) (a : Addr) (v : Old) : Prop where
  later : H<t
  decoded : decodeTrialBits P.w P.state r=some (.closure t m a v)
  step : Stop.fires P t m a v
  who : m.state=F.hot
  head : m.outHead=1
  danger : dangerB a (Staged.contents P m a v)=true
  outside : m≠Cut.states P t
  absentL : ¬seen P (left P t m v)
  absentR : ¬seen P (right P t m v)
  split : left P t m v≠right P t m v

theorem actual {F : Verdict.Rule P.D.toTM} (fit : P.D.w<P.w) (g : Cut.ghost P F H r) :
    ∃ t m a v, Triple P F H r t m a v := by
  obtain ⟨t,l,m,a,v,d,u,f,one,b,n⟩ := g
  obtain ⟨z,q⟩ := opposite d one fit
  have x := (Early.oldFits (P:=P) d).2
  exact ⟨t,m,a,v,l,d,u,f,one,b,n,dark fit x n _,dark fit z n _,q⟩

variable {U : Finset Bits} {m : Meta (pack D pad).D.toTM.Q}
theorem readout (l : rows (page D pad) U)
    (x : First (page D pad) U (order D pad) r)
    (w : Triple (pack D pad) (rule D) H r t m a v)
    (u : contender (page D pad) U (order D pad) r c) :
    ∃ C : RawCircuit, c=C.encode ∧ C.encode.length≤(page D pad).length^3 ∧
      values (pack D pad) t m a v C := by
  have y : Cut.ghost (pack D pad) (rule D) 0 r := ⟨t,lt_of_le_of_lt (Nat.zero_le _) w.later,m,a,v,w.decoded,w.step,w.who,w.head,w.danger,w.outside⟩
  obtain ⟨C,rfl⟩ := raw l y u
  have f : faithful U (order D pad) :=
    coding (P:=pack D pad) (F:=rule D) (fun i b => (l i).mp b)
  have miss := (common x f).2 _ u
  exact ⟨C,rfl,u.1,old_values w.decoded w.step.2.1 w.head w.danger
    (fun ok => miss ((Cut.worker D pad C r).mpr ok))⟩

end
end KnotRoundTrip.Next.Shore.Pivot
