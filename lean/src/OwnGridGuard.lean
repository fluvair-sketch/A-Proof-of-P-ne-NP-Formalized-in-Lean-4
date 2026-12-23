import OwnGridBill
import OwnGridSchedule
import OwnGridStore

/-! The full raw row proof with reusable two-part equality,
comparison and diagonal wires. No entry is billed by its bit length. -/
namespace CoastlineQ.Own.Plain
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next.Coast.Native
open Quant Motion
open scoped Classical
noncomputable section
variable {P : Packet} {F : Model P.D.toTM} {T R b B p u : ℕ} {f : Cfg 1 P.D.toTM.Q}

theorem compile (period : Repeats F.predict u p)
    (path : P.D.toTM.reachesIn T P.cfg f) (init : marked (M:=P.D.toTM) P.cfg)
    (small : radius P.D.toTM P.cfg T R)
    (fits : P.D.w<P.w) (time : T<2^P.w) (head : R<2^b) (l : b≤P.w)
    (clock : T<2^(b+b)) (pre : u≤2^b) :
    ∃ G : RawCircuit, G.WellFormed (width P.w) ∧
      G.length≤scaleCost P.D u p*(P.w+2^b+R+changes F P.cfg T+1) ∧
      ∀ t m a v, NativeFits P.w t m a →
        (inv P G t m a v=true ↔ (test F P.cfg T R).rel t m a v) := by
  obtain ⟨E,cover,len⟩ := partition (fun t => calm F (frame P.D.toTM P.cfg t)) T
  obtain ⟨S,valid,n⟩ := calendar F path init R
  have roomy := head.trans_le (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) l)
  obtain ⟨C,ready,bill⟩ := buy fits period.pos l head
  have control := Plain.write_schedule ready period T clock head pre P.cfg E
    (fun e m => ⟨(cover.1 e m).1,(cover.1 e m).2.1⟩) small
  have cells := store ready clock valid
  obtain ⟨D,q,h⟩ := (control.and cells).make ready.common.top
  obtain ⟨G,w,k,z⟩ := Bus.output q.top h
  have le := q.fee.trans (Nat.add_le_add_right bill _)
  refine ⟨G,w,charge n len ?_,?_⟩
  · rw [k];exact Nat.succ_le_succ le
  intro t m a v g
  let x : Bus.Reading P.D P.w := ⟨t,m,a,v,g⟩
  have y := z x
  change (G.eval? ((Bus.panel P.D P.w).bits x)).getD false=true ↔ _
  rw [y,Option.getD_some]
  refine (show ∀ {a : Prop} {d : Decidable a}, @decide a d=true ↔ a from
    fun {_ _} => decide_eq_true_iff).trans ?_
  change schedule F P.cfg T R P.w u p E x ∧ (∀ e∈S, row P.w R e x) ↔ _
  rw [read_schedule period time roomy path init small cover x]
  refine and_congr_right fun active => ?_
  exact read_store valid roomy time x active.1

theorem issue (good : Correct F) (period : Repeats F.predict u p)
    (path : P.D.toTM.reachesIn T P.cfg f) (halt : P.D.toTM.halted f)
    (no : f.output.cells 1≠Γ.one) (init : marked (M:=P.D.toTM) P.cfg)
    (small : radius P.D.toTM P.cfg T R) (pos : 1≤R)
    (base : metaAtMost B (viewMeta P.cfg)) (limit : B+P.d<2^P.w)
    (fits : P.D.w<P.w) (time : T<2^P.w) (head : R<2^b) (l : b≤P.w)
    (clock : T<2^(b+b)) (pre : u≤2^b) :
    ∃ G : RawCircuit, G.WellFormed (width P.w) ∧
      G.length≤scaleCost P.D u p*(P.w+2^b+R+changes F P.cfg T+1) ∧
      ∀ r∈rows P, clears P.D P.w P.d P.cfg P.state G r := by
  obtain ⟨G,w,k,act⟩ := Plain.compile (P:=P) period path init small fits time head l clock pre
  have legal : Valid P.cfg P.d (test F P.cfg T R) := valid good path halt no small pos
  refine ⟨G,w,k,fun r _ => real_guard legal base limit ?_ P.state r⟩
  intro t m a v fit
  refine (act t m a v fit).trans ⟨fun h => ⟨?_,h⟩,fun h => h.2⟩
  exact visible base path h.1.1 h.1.2

end
end CoastlineQ.Own.Plain
#print axioms CoastlineQ.Own.Plain.compile
#print axioms CoastlineQ.Own.Plain.issue
