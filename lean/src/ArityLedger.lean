import ArityReply

/-! The very same factored response has the old unique positive terminal obstruction, but its two bills are already at the diagonal threshold. This statement is independent of the cost of producing the response. -/
namespace KnotRoundTrip.Next.Scope.Arity
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open scoped Classical
noncomputable section
variable {n m i j k : ℕ} {φ ψ : CNF} {a b u v x y z w h : W}

open PNP.Replay PNP.ArithmeticTransfer
open BarrierRoundTrip.Positive (validPacket markedLaw sent yes exhaustive)
open BarrierRoundTrip.Positive.Lap (ledger precision fullPrice missed missed_iff probe probe_yes solved)
open Together (Interval)
variable {H : W → W}

theorem no_miss (g : complete H) (x : W) : x∉missed (run H) := by
  intro h
  obtain ⟨v,q⟩ := (missed_iff _ _).mp h
  exact q (((right g).2 x trivial _ ((probe_yes x).mpr v)).1)
theorem exact_price (g : complete H) (x : W) :
    let u := ledger (run H) x
    let q := precision x
    Accurate u q ∧ u.first.price q=fullPrice x ∧ u.second.price q=0 ∧
    u.total q=fullPrice x ∧
    ∀ v : Book (3*Shores.span x), Accurate v q → u.total q ≤ v.total q := by
  obtain ⟨t,_,_,_,_,e,low⟩ := BarrierRoundTrip.Positive.Lap.settle (run H) x
  have ge := not_lt.mp (mt (BarrierRoundTrip.Positive.Lap.strict_on_first (run H) x).mp (no_miss g x))
  refine ⟨t,?_,?_,e,low⟩ <;> rw [Book.total] at e <;> omega

theorem full (g : complete H) (s : PNP.Weaving.Supply) (x : W) :
    let u := LapPrice.joint s (ledger (run H) x)
    let q := precision x
    u.precise q ∧ u.first.price q=fullPrice x ∧ u.second.price q=0 ∧
    u.charge q=fullPrice x ∧
    ∀ v : Joint s (Shores.span x), v.precise q → u.charge q ≤ v.charge q := by
  obtain ⟨t,r,_,_,l⟩ := BarrierRoundTrip.Positive.Lap.source_settlement s (run H) x
  obtain ⟨_,a,b,_⟩ := exact_price g x
  exact ⟨t,a,b,r,l⟩

def terminal (H : W → W) (x : W) :=
  let b := H (word x)
  let w := reply b b
  Thread.best x b ∧ exhaustive x b w ∧ sent b w false=2 ∧ sent b w true=1 ∧
  ∀ n (I : Interval), I.alarm=I.stopwatch ∧ ¬markedLaw (sent b w) n I.alarm I.stopwatch ∧
    ∃! a, yes x a ∧ ¬markedLaw (sent a (reply b a)) n I.alarm I.stopwatch

theorem exceptional (g : complete H) (x : W) : terminal H x := by
  have h := g x
  have a := (truth h).1 (BarrierRoundTrip.Positive.terminal h).1
  obtain ⟨l,r⟩ := BarrierRoundTrip.Positive.actual_count h a.1
  refine ⟨h,a,l,r,fun n I => ⟨I.totals,BarrierRoundTrip.Positive.sent_law h a.1 n I,?_⟩⟩
  simpa only [start] using BarrierRoundTrip.Positive.Lap.unique_failure (right g) (x:=x) trivial n I

theorem time_free :
    complete unrestricted ∧
    ∀ x, terminal unrestricted x ∧
      (ledger (run unrestricted) x).second.price (precision x)=0 ∧
      (ledger (run unrestricted) x).total (precision x)=fullPrice x :=
  ⟨total,fun x => ⟨exceptional total _,(exact_price total x).2.2.1,(exact_price total x).2.2.2.1⟩⟩

end
end KnotRoundTrip.Next.Scope.Arity
