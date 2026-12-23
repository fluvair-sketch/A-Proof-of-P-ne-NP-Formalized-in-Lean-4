import OwnOutKeep
import OwnOutPrint
import OwnLongWalk
import OwnReach

/-! A separately priced observer can be chosen after seeing the
output address. Thus *all* output addresses are pinned at once in
the common support, with no sum over the address space. -/
namespace CoastlineQ.Own.Output
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next.Coast.Native
open Quant AllBack Backward
open scoped Classical
noncomputable section

variable {P : Packet} {F : OutControl.Colors P.D.toTM} {k r s t h b n : ℕ}

def affordable (P : Packet) (k : ℕ) :=
  ∀ r<2^P.w, ∃ G, candidate P G ∧ G.length≤k*(P.w+1) ∧
    ∀ t m a v, NativeFits P.w t m a → inv P G t m a v=true →
      ∀ i, a i=Writable.out r → v i=P.cfg.output.cells r

theorem make (law : OutControl.Law P.D.toTM F) (start : startOK P)
    (initial : F.ok P.cfg.state ∧ ∀ o, F.seen P.cfg.state o)
    (test : ∀ r<2^P.w, Early.Tests P.D P.w (k*(P.w+1)) (fun _ m a v => fixed P F r m a v)) :
    affordable P k := by
  intro r l
  obtain ⟨G,w,fee,v⟩ := render (P:=P) (test r l)
  exact ⟨G,⟨w,closed_out law start initial v⟩,fee,
    fun _ _ _ _ fit e => ((read v fit).mp e).2.2⟩

def anchored (P : Packet) (b : ℕ) :=
  ∀ t (m : Meta P.D.toTM.Q) (a : Addr) (v : Ink), NativeFits P.w t m a →
    query P.D P.w t m a v∈jointly P b →
      ∀ i r, a i=Writable.out r → v i=P.cfg.output.cells r

theorem price (clk : P.w=2*n+3) (low : affordable P k)
    (room : 2048*(k*(2*n+3+1)+n+1)≤b) : anchored P b := by
  intro t m a v fit old i r slot
  have loc := fit.2.2.2.2 i
  rw [slot,addressAtMost] at loc
  obtain ⟨G,cand,l,hit⟩ := low r (by have := Nat.two_pow_pos P.w;omega)
  have fare := charged clk cand.1
  rw [clk] at l
  exact hit _ _ _ _ fit (old G cand (by omega)) i slot

theorem true_value (paid : affordable P k) (codec : Stop.Codec P)
    (neg : Negative P.D P.w P.d P.cfg) {c : Cfg 1 P.D.toTM.Q}
    (path : P.D.toTM.reachesIn t P.cfg c) (time : t≤P.d) (live : c.state≠P.D.toTM.qhalt)
    (l : r<2^P.w) : c.output.cells r=P.cfg.output.cells r := by
  obtain ⟨G,cand,_,h⟩ := paid r l
  let a := Tickets.two (Writable.out r) (Writable.work 0)
  have inj : Function.Injective a := by
    intro i j e
    fin_cases i <;> fin_cases j <;> first | rfl | contradiction
  have small (i) : addressAtMost (2^P.w-1) (a i) := by
    fin_cases i
    · exact Nat.le_sub_one_of_lt l
    exact Nat.zero_le _
  obtain ⟨B,radius,room⟩ := neg.space
  obtain ⟨i,w,o⟩ := Motion.natural path radius (le_refl t)
  have eq : Motion.ctrl P.D.toTM P.cfg t=viewMeta c :=
    congrArg viewMeta (Elevator.Third.sim _ path)
  rw [eq] at i w o
  have f : NativeFits P.w t (viewMeta c) a := ⟨by omega,by omega,by omega,by omega,small⟩
  exact h _ _ _ _ f (Reach.must codec neg cand path time live a inj small) 0 rfl

variable {a : Addr} {u : Lineage.Row P}

theorem old_out (pin : anchored P b)
    (step : Lineage.Kept P (jointly P b) t h a u) :
    u.old (.inr true)=P.cfg.output.cells u.ctrl.outHead := by
  have heads := (Early.oldFits step.dec).2
  have key := NativeJoin.heads_available step.support
  have mem := (see _ _ _ _ _ _).mp key
  exact pin _ _ _ _ heads (descend (joint_closed P b) h mem) 1 _ rfl

theorem work_only (pin : anchored P b) (paid : affordable P k)
    (codec : Stop.Codec P) (neg : Negative P.D P.w P.d P.cfg)
    {f : Cfg 1 P.D.toTM.Q} {side : Bool}
    (split : Lineage.Conflict P (jointly P b) t h a u f side) : side=false := by
  apply Bool.eq_false_iff.mpr
  intro st
  subst side
  have bounds := (Early.oldFits (P:=P) split.kept.dec).1
  have live : f.state≠P.D.toTM.qhalt := by
    change (viewMeta f).state≠_
    rw [←split.header]
    exact split.kept.active.2.1
  have same := true_value paid codec neg split.trace split.kept.active.1.le live bounds.2.2.2.1
  exact split.mismatch ((old_out pin split.kept).trans same.symm)

end
end CoastlineQ.Own.Output
#print axioms CoastlineQ.Own.Output.make
#print axioms CoastlineQ.Own.Output.price
#print axioms CoastlineQ.Own.Output.work_only
