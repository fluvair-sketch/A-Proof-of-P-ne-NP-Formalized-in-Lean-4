import QuantEarlyBudget

/-! Distinguish the clock written in an adversarial row from the
length of the actual run. If the real run has already halted then
the bounded prefix can be sealed: later counterfactual times are
explicitly rejected, using one more comparison of a w-bit field. -/
namespace CoastlineQ.Quant.Early
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next.Coast.Native
open scoped Classical
noncomputable section
variable {P : Packet} {H : ℕ} {U : Finset Writable}
    {ctrl : ℕ → Meta P.D.toTM.Q} {ink : ℕ → Writable → Γ}
    {A B : BoolInv 2 P.D.toTM.Q}

theorem follows (g : Segment P H U ctrl ink) {t j : ℕ} {c f : Cfg 1 P.D.toTM.Q}
    (r : P.D.toTM.reachesIn t c f) (bound : j+t≤H)
    (input : c.input.cells=P.cfg.input.cells)
    (metaEq : ctrl j=viewMeta c) (vals : ink j=viewCell c) :
    ctrl (j+t)=viewMeta f ∧ ink (j+t)=viewCell f := by
  induction r generalizing j with
  | zero => exact ⟨metaEq,vals⟩
  | @step c k t c' s r ih =>
    have active : (ctrl j).state≠P.D.toTM.qhalt := by
      rw [metaEq];exact P.D.toTM.state_ne_qhalt_of_step s
    obtain ⟨next,write⟩ := g.step j (by omega) active
    obtain ⟨h,m,cells⟩ := exactLocalStep s input
    rw [metaEq,vals] at next
    have sync : ctrl (j+1)=viewMeta k := next.trans m.symm
    have every : ink (j+1)=viewCell k := by
      funext a
      have e := write a
      rw [metaEq,vals] at e
      exact e.trans (cells a).symm
    have out := ih (j:=j+1) (by omega) h sync every
    rwa [show j+(t+1)=j+1+t by omega]

theorem stop (g : Segment P H U ctrl ink) {f : Cfg 1 P.D.toTM.Q}
    (r : P.D.toTM.reachesIn H P.cfg f) (halt : P.D.toTM.halted f) :
    (ctrl H).state=P.D.toTM.qhalt := by
  have e := (follows g r (j:=0) (by omega) rfl g.init g.content).1
  rw [Nat.zero_add] at e
  rw [e];exact halt

theorem sealed (g : Segment P H U ctrl ink) (read : Reads P H U ctrl ink A)
    (halt : (ctrl H).state=P.D.toTM.qhalt)
    (cut : ∀ t≤P.d, ∀ m a v, B t m a v=true ↔ t≤H ∧ A t m a v=true) :
    ∀ r∈rows P, testTrialBits P.D.toTM P.cfg P.d P.w P.state B r=true := by
  intro r _
  rw [testTrialBits]
  cases e : decodeTrialBits (k:=2) P.w P.state r with
  | none => rfl
  | some z =>
    cases z with
    | initial a =>
      simp only [testTrial]
      split
      · refine (cut _ (Nat.zero_le _) _ _ _).mpr ⟨Nat.zero_le _,
          (read _ _ _ _ (initial_fits g (Stop.initialBound e))).mpr ?_⟩
        intro _
        rw [g.init,g.content]
        exact ⟨rfl,fun _ _ => rfl⟩
      · rfl
    | closure t m a v =>
      apply (Stop.transition _ _ _ _ _ _).mpr
      intro eligible old
      have distinct := eligible.2.2.1
      have seed : B t m a (fun i => v (.inl i))=true :=
        NativeJoin.prior_at old Sum.inl (fun _ _ o => o) ((distinctB_correct _).mp distinct)
      obtain ⟨le,sig⟩ := (cut _ eligible.1.le _ _ _).mp seed
      have me := ((read _ _ _ _ (oldFits e).1).mp sig le).1
      have lt : t<H := by
        apply lt_of_le_of_ne le
        intro eq
        have final : m.state=P.D.toTM.qhalt := by rw [me,eq];exact halt
        exact eligible.2.1 final
      have same : B t m=A t m := by
        funext a v
        exact Bool.eq_iff_iff.mpr ((cut _ eligible.1.le m a v).trans (and_iff_right le))
      have usable : NativeJoin.prior A t m a v=true := by
        rw [NativeJoin.prior] at old ⊢
        rwa [same] at old
      exact (cut (t+1) eligible.1 _ _ _).mpr ⟨lt,(safe_step g read e eligible.2.1 usable distinct lt).1⟩
    | forbid t m a v =>
      simp only [testTrial]
      split
      · rename_i cond
        have no : B t m a v≠true := by
          intro yes
          obtain ⟨small,accept⟩ := (cut t cond.1 _ _ _).mp yes
          obtain ⟨t₁,t₂,t₃,t₄,_⟩ := forbid_fields _ _ _ _ _ _ e
          have len (i) : readNatField r i P.w<2^P.w := by
            unfold readNatField
            exact (Nat.fromBits_lt_pow_length _).trans_le
              (Nat.pow_le_pow_right (by decide) (List.length_take_le _ _))
          have fit : NativeFits P.w t m a :=
            ⟨t₁.trans_lt (len _),t₂.trans_lt (len _),t₃.trans_lt (len _),
              t₄.trans_lt (len _),Stop.forbidBound e⟩
          obtain ⟨me,cells⟩ := (read _ _ _ _ fit).mp accept small
          obtain ⟨i,loc,p⟩ := (dangerB_correct _ _).mp cond.2.2.2
          have right := cells i (by rw [loc];exact g.out)
          rw [loc] at right
          exact g.safe _ small (by rw [←me];exact cond.2.1) (right.symm.trans p)
        rw [Bool.eq_false_iff.mpr no];rfl
      · rfl

end
end CoastlineQ.Quant.Early
#print axioms CoastlineQ.Quant.Early.follows
#print axioms CoastlineQ.Quant.Early.sealed
