import ClipEnd

/-! The complete guard, including forbidden outputs at times
that do not lie on the actual trajectory. -/
namespace KnotRoundTrip.Next.Shore.Clip
open Complexity Complexity.TM Complexity.CircuitCode
open Coast.Native
open CoastlineQ.Quant
open CoastlineQ.Quant.Early
open CoastlineQ.NativeJoin (Old Loc prior prior_at)
open scoped Classical
noncomputable section
variable {P : Packet} {H t j n : ℕ} {U : Finset Writable}
  {ctrl : ℕ → Meta P.D.toTM.Q} {ink : ℕ → Writable → Γ}
  {A : BoolInv 2 P.D.toTM.Q} {m : Meta P.D.toTM.Q} {a : Addr}
  {v : Old} {r : Bits}

theorem valid {v : Ink} (d : decodeTrialBits (k:=2) P.w P.state r=some (.forbid t m a v)) :
    NativeFits P.w t m a := by
  have small (o : ℕ) : readNatField r o P.w < 2^P.w := by
    unfold readNatField
    exact (Nat.fromBits_lt_pow_length _).trans_le
      (Nat.pow_le_pow_right (by decide) (List.length_take_le _ _))
  obtain ⟨z,x,y,w,_⟩ := forbid_fields _ _ _ _ _ _ d
  exact ⟨by rw [z];apply small,by rw [x];apply small,by rw [y];apply small,by rw [w];apply small,
    Stop.forbidBound d⟩

theorem accepted (s : Segment P H U ctrl ink) (stop : (ctrl H).state=P.D.toTM.qhalt)
    (read : Closed P H U ctrl ink A) (r : Bits) :
    testTrialBits P.D.toTM P.cfg P.d P.w P.state A r=true := by
  unfold testTrialBits
  cases d : decodeTrialBits (k:=2) P.w P.state r with
  | none => rfl
  | some z =>
    cases z with
    | initial a =>
      simp only [testTrial]
      split
      · refine (read _ _ _ _ (Early.initial_fits s (Stop.initialBound d))).mpr
          ⟨Nat.zero_le _,fun _ => ?_⟩
        rw [s.init,s.content]
        exact ⟨rfl,fun _ _ => rfl⟩
      rfl
    | closure t m a v =>
      apply (Stop.transition _ _ _ _ _ _).mpr
      intro act prev
      exact advance s stop read d act.2.1 prev act.2.2.1
    | forbid t m a v =>
      simp only [testTrial]
      split
      · next guard =>
        rw [Bool.not_eq_true']
        apply Bool.eq_false_iff.mpr
        intro yes
        obtain ⟨early,w⟩ := (read _ _ _ _ (valid d)).mp yes
        obtain ⟨same,g⟩ := w early
        obtain ⟨i,addr,one⟩ := (dangerB_correct _ _).mp guard.2.2.2
        have val := g i (by rw [addr];exact s.out)
        rw [addr,one] at val
        exact s.safe _ early (same ▸ guard.2.1) val.symm
      rfl

end
end KnotRoundTrip.Next.Shore.Clip
