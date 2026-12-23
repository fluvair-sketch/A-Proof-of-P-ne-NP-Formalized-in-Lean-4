import OwnScanStore
import OwnTruth

/-! Serialize a projected full run, using the sparse event and
address bounds. The check is universal over all original words,
including counterfactual configurations and clipped fields. -/
namespace CoastlineQ.Own.Motion
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next.Coast.Native
open Quant
open scoped Classical
noncomputable section
variable {P : Packet} {F : Model P.D.toTM} {T R b B p u : ℕ} {f : Cfg 1 P.D.toTM.Q}

theorem compile (period : Repeats F.predict u p)
    (path : P.D.toTM.reachesIn T P.cfg f) (init : marked (M:=P.D.toTM) P.cfg)
    (small : radius P.D.toTM P.cfg T R)
    (fits : P.D.w<P.w) (time : T<2^b) (head : R<2^b) (l : b≤P.w) :
    ∃ G : RawCircuit, G.WellFormed (width P.w) ∧
      G.length≤cost P.D u p P.w b R (changes F P.cfg T) ∧
      ∀ t m a v, NativeFits P.w t m a →
        (inv P G t m a v=true ↔ (test F P.cfg T R).rel t m a v) := by
  obtain ⟨E,cover,len⟩ := partition (fun t => calm F (frame P.D.toTM P.cfg t)) T
  obtain ⟨S,valid,n⟩ := calendar F path init R
  obtain ⟨C,ready,bill⟩ := bank fits period.pos R
  have control := write_schedule ready l F P.cfg T u E
  have cells := Bus.all (P:=fun e => row (D:=P.D) (w:=P.w) b R e)
    S (fun e _ => one ready l e)
  obtain ⟨D,q,h⟩ := (control.and cells).make ready.top
  obtain ⟨G,w,k,z⟩ := Bus.output q.top h
  have le := q.fee.trans (Nat.add_le_add_right bill _)
  refine ⟨G,w,price n len ?_,?_⟩
  · rw [k];exact Nat.succ_le_succ le
  intro t m a v g
  let x : Bus.Reading P.D P.w := ⟨t,m,a,v,g⟩
  have y := z x
  change (G.eval? ((Bus.panel P.D P.w).bits x)).getD false=true ↔ _
  rw [y,Option.getD_some]
  refine (show ∀ {a : Prop} {d : Decidable a}, @decide a d=true ↔ a from
    fun {_ _} => decide_eq_true_iff).trans ?_
  change schedule F P.cfg T R b u p E x ∧ (∀ e∈S, row b R e x) ↔ _
  rw [read_schedule period time head path init small cover x]
  refine and_congr_right fun active => ?_
  exact read_store valid head time x active.1

theorem issue (good : Correct F) (period : Repeats F.predict u p)
    (path : P.D.toTM.reachesIn T P.cfg f) (halt : P.D.toTM.halted f)
    (no : f.output.cells 1≠Γ.one) (init : marked (M:=P.D.toTM) P.cfg)
    (small : radius P.D.toTM P.cfg T R) (pos : 1≤R)
    (base : metaAtMost B (viewMeta P.cfg)) (limit : B+P.d<2^P.w)
    (fits : P.D.w<P.w) (time : T<2^b) (head : R<2^b) (l : b≤P.w) :
    ∃ G : RawCircuit, G.WellFormed (width P.w) ∧
      G.length≤cost P.D u p P.w b R (changes F P.cfg T) ∧
      ∀ r∈rows P, clears P.D P.w P.d P.cfg P.state G r := by
  obtain ⟨G,w,k,act⟩ := compile (P:=P) period path init small fits time head l
  have legal : Valid P.cfg P.d (test F P.cfg T R) := valid good path halt no small pos
  refine ⟨G,w,k,fun r _ => real_guard legal base limit ?_ P.state r⟩
  intro t m a v fit
  refine (act t m a v fit).trans ⟨fun h => ⟨?_,h⟩,fun h => h.2⟩
  exact visible base path h.1.1 h.1.2

theorem within {N : ℕ} (neg : Negative P.D P.w P.d P.cfg)
    (good : Correct F) (period : Repeats F.predict u p) (init : marked (M:=P.D.toTM) P.cfg)
    (path : P.D.toTM.reachesIn T P.cfg f) (halt : P.D.toTM.halted f)
    (small : radius P.D.toTM P.cfg T R) (pos : 1≤R)
    (time : T<2^b) (head : R<2^b) (l : b≤P.w)
    (pay : KnotRoundTrip.Next.Coast.Table.price (width P.w)
      (cost P.D u p P.w b R (changes F P.cfg T))≤N^3) : Binary.works P N := by
  obtain ⟨B,base,lim⟩ := neg.space
  obtain ⟨_,_,r,h,g⟩ := neg.trace
  have no : f.output.cells 1≠Γ.one := by
    rw [Truth.unique path r halt h];exact g
  obtain ⟨G,w,c,y⟩ := issue (P:=P) good period path halt no init small pos
    base lim neg.stateFits time head l
  exact ⟨G,⟨w,(RawCircuit.encode_length_le _ _ _ rfl w.2).trans
    ((KnotRoundTrip.Next.Coast.Table.mono c).trans pay)⟩,y⟩
end
end CoastlineQ.Own.Motion
#print axioms CoastlineQ.Own.Motion.compile
#print axioms CoastlineQ.Own.Motion.issue
#print axioms CoastlineQ.Own.Motion.within
