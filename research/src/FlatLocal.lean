import FlatExtend

/-! All four rows meet the actual printed 3-CNF support test. The count of each binary answer pair is exactly independent of the window supplying it. Only previously observed columns are compared. -/
namespace KnotRoundTrip.Next.AnyTicket.Flat
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Shore
open Quartet (Window Four Obs four hub gateH gateY left right last)
open scoped Classical
noncomputable section
variable {n m i j k : ℕ} {φ ψ : CNF} {a b u v : TotalAssignment} {x y z w : W}

variable {U V : Window}
def target (z : W) (i j : ℕ) :=
  if showBit i ∧ showBit j then answer (kind z i) (kind z j) else 0

theorem both_true (z : W) (h : i∈Quartet.marks U) (l : j∈Quartet.marks U) :
    Quartet.histogram (table z) U i j true true = target z i j := by
  rw [Quartet.histogram,Quartet.prob]
  by_cases a : showBit i <;> by_cases b : showBit j
  · simpa only [Quartet.pick,table,chart,target,a,b,true_and,ite_true,tally,score] using pair z h l
  all_goals simp [Quartet.pick,table,chart,target,a,b,Quartet.ticks]

theorem unary (z : W) (h : i∈Quartet.marks U) :
    Quartet.mass (Quartet.pick (table z) U i) true = target z i i := by
  rw [Quartet.marginal,←Quartet.prob];exact both_true z h h

theorem legal_all (z : W) : Quartet.Local z (table z) := by
  refine ⟨fun u f s => (Quartet.accepted_iff f).mpr (local_real z u s),?_⟩
  intro u v _ _ i e j f
  obtain ⟨a,b⟩ := Finset.mem_inter.mp e
  obtain ⟨c,d⟩ := Finset.mem_inter.mp f
  funext p q
  exact Quartet.moments ((unary z a).trans (unary z b).symm) ((unary z c).trans (unary z d).symm)
    ((both_true z a c).trans (both_true z b d).symm) p q

theorem data_value (z : W) (p : Key) (i : ℕ) (s : Sample) :
    chart z s (data p i)=s.2.1 := by
  obtain ⟨l,_,_,g⟩ := at_cell p i (by decide : 0<4)
  simp [chart,data,showBit,kind,g,not_lt.mpr l,bit,main]
theorem first_lamp (z : W) (p : Key) (j : ℕ) (s : Sample) :
    chart z s (gateH j p)=light s (label z p j) := by
  obtain ⟨l,h,u,g⟩ := at_cell p j (by decide : 1<4)
  simp [chart,gateH,showBit,kind,g,not_lt.mpr l,h,u,bit,mark]
theorem second_lamp (z : W) (p : Key) (j : ℕ) (s : Sample) :
    chart z s (gateY j p)=if red p then light s (label z p j) else false := by
  obtain ⟨l,h,u,g⟩ := at_cell p j (by decide : 2<4)
  simp [chart,gateY,showBit,kind,g,not_lt.mpr l,h,u,bit,mark]
theorem kindH (z : W) (p : Key) (j : ℕ) :
    kind z (gateH j p)=mark (label z p j) := (shaped _ _ _ (show 1<4 by decide)).trans rfl
theorem kindY (z : W) (p : Key) (j : ℕ) :
    kind z (gateY j p)=mark (label z p j) := (shaped _ _ _ (show 2<4 by decide)).trans rfl
theorem kindData (z : W) (p : Key) (j : ℕ) :
    kind z (data p j)=main 3 := (shaped _ _ _ (show 0<4 by decide)).trans rfl

end
end KnotRoundTrip.Next.AnyTicket.Flat
