import OwnCompile

/-! Move the single old-pair obligation through the local closure
checker, including unreachable trial rows. -/
namespace CoastlineQ.Own
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next.Coast.Native
open Quant
open NativeJoin (prior meet Loc Old)
open scoped Classical
noncomputable section

variable {P : Packet} {Z : Zones P.D.toTM} {b : Bool}
  {A R : BoolInv 2 P.D.toTM.Q} {t : ℕ} {m : Meta P.D.toTM.Q} {a : Addr} {v : Old}

theorem initial (mark : startOK P) (e : Entry Z P.cfg.state)
    (read : measured P Z b R) (g : ∀ i, addressAtMost (2^P.w-1) (a i)) :
    R 0 (viewMeta P.cfg) a (Staged.initial P a)=true := by
  apply (read _ _ _ _ g).mpr
  exact ⟨e.1,fun h => (e.2.1 h).elim,fun i => mark (a i),
    fun _ => ⟨e.2.2.1,fun h => (e.2.2.2.1 h).elim⟩⟩

theorem both (law : Law P.D.toTM Z) (mark : startOK P) (e : Entry Z P.cfg.state)
    (read : measured P Z b R) (cap : 0<P.w) (base : closed P A)
    (cut : b=true → denies P Z A) :
    closed P (meet A R) := by
  intro r good
  have org := base r good
  have inside := good.2
  unfold Stop.interior at inside
  unfold testTrialBits at org ⊢
  cases dec : decodeTrialBits (k:=2) P.w P.state r with
  | none => rfl
  | some z =>
    rw [dec] at inside org
    cases z with
    | forbid => exact inside.elim
    | initial u =>
      simp only [testTrial] at org ⊢
      split
      · rename_i h
        rw [ite_eq_left h] at org
        exact (Bool.and_eq_true _ _).mpr ⟨org, initial mark e read (Stop.initialBound dec)⟩
      · rfl
    | closure j q u y =>
      apply (Stop.transition _ _ _ _ _ _).mpr
      intro act old
      exact (Bool.and_eq_true _ _).mpr
        ⟨(Stop.transition _ _ _ _ _ _).mp org act (lift_prior old).1,
          guarded law read cap cut dec act old⟩

/-- On an actual accepted set of premises, a dangerous terminal row
must have its output head *at* 1 and its exact old control state must
be the positive latch. No tape reachability assumptions are used. -/
theorem fired (law : Law P.D.toTM Z) (read : measured P Z b R)
    (step : Stop.fires P t m a v) (old : prior R t m a v=true)
    (bad : dangerB a (Staged.contents P m a v)=true) :
    m.outHead=1 ∧ m.state=Z.yes ∧ b=false := by
  obtain ⟨⟨r,_,d⟩,act,halt⟩ := step
  have hs := (direct read (Early.oldFits d).2).mp (NativeJoin.heads_available old)
  have last := (law.step m.state (P.cfg.input.cells m.inputHead) (v (.inr false))
    (v (.inr true)) hs.1 act.2.1).2.2.1 halt
  have hit := hs.2.1 last.1
  obtain ⟨i,slot,one⟩ := (dangerB_correct _ _).mp bad
  unfold Staged.contents at one
  rw [slot,nextCell,ite_eq_left ⟨by omega,hit.symm⟩] at one
  have yes := last.2 one
  refine ⟨hit,yes,Bool.eq_false_iff.mpr fun strong => (hs.2.2.2 strong).1 ?_⟩
  rw [yes]
  exact law.positive

theorem merge {C D : RawCircuit} (wf : C.WellFormed (width P.w))
    (ok : D.WellFormed (width P.w)) :
    ∃ G : RawCircuit, G.WellFormed (width P.w) ∧ G.length≤C.length+D.length+1 ∧
      inv P G=meet (inv P C) (inv P D) := by
  obtain ⟨G,u,k,h⟩ := Raw.conjunction wf ok
  refine ⟨G,u,k,?_⟩
  funext i s a v
  exact h _ (fixed (raw:=P.D) (w:=P.w) (t:=i) s a v)

theorem protect {C D : RawCircuit} (codec : Stop.Codec P)
    (law : Law P.D.toTM Z) (mark : startOK P) (e : Entry Z P.cfg.state)
    (wf : C.WellFormed (width P.w)) (base : closed P (inv P C))
    (ok : D.WellFormed (width P.w)) (read : measured P Z b (inv P D))
    (cut : b=true → denies P Z (inv P C)) :
    ∃ G : RawCircuit, G.WellFormed (width P.w) ∧ G.length≤C.length+D.length+1 ∧
      Stop.inductiveOn P id (Raw.labels (width P.w) G) ∧
      ∀ k s, (s=true → k.1=Z.yes → b=false → False) → Side.localOK P k s G := by
  obtain ⟨G,u,k,h⟩ := merge (P:=P) wf ok
  have pos : 0<P.w := Nat.zero_lt_of_lt codec.fit
  have stable := both law mark e read pos base cut
  have internal : Stop.inductiveOn P id (Raw.labels (width P.w) G) :=
    (inner P G).mpr (h.symm ▸ stable)
  refine ⟨G,u,k,internal,fun i s no => ⟨u,internal,?_⟩⟩
  intro j q a v step key side old
  apply Bool.eq_false_iff.mpr
  intro bad
  rw [read_back,h] at old
  obtain ⟨out,state,weak⟩ := fired law read step (lift_prior old).2 bad
  apply no _ _ weak
  · rw [←side,decide_eq_true out]
  · rw [←key];exact state

theorem finish {G : RawCircuit} (codec : Stop.Codec P) (e : Entry Z P.cfg.state)
    (ok : G.WellFormed (width P.w)) (inside : Stop.inductiveOn P id (Raw.labels (width P.w) G))
    (cover : ∀ k s, Side.localOK P k s G) :
    ∃ B : RawCircuit, B.WellFormed (width P.w) ∧
      B.length≤G.length+64*(P.w+1)+4 ∧ ∀ r∈rows P, clears P.D P.w P.d P.cfg P.state B r := by
  have safe : Stop.safeStart P := fun halt => (e.2.2.2.2 halt).elim
  have done := Stop.whole P id safe inside (fun i _ j m a v f k old =>
    (cover i _).2.2 j m a v f k rfl old)
  obtain ⟨B,w,k,u⟩ := Raw.close codec ok
  refine ⟨B,w,k,fun r l => ?_⟩
  rw [clears,Stop.test_eq u]
  exact done _ l

end
end CoastlineQ.Own
#print axioms CoastlineQ.Own.both
#print axioms CoastlineQ.Own.fired
#print axioms CoastlineQ.Own.protect
#print axioms CoastlineQ.Own.finish
