import CubeAliases

/-! Every objection to the actual all-negative guard is a literal INIT
challenge. A different binary name of that same challenge works for
every code, including malformed ones, by CubeAliases. -/
namespace KnotRoundTrip.Next.Saturation.Aliases
open Complexity Complexity.TM Complexity.CircuitCode CoastlineQ.Own CoastlineQ
open Feedback.Native
open scoped Classical
noncomputable section
variable {j pad w : ℕ} {M : TM j} {x p : W} {C : RawCircuit}

theorem clock_width (v : p∈Shore.dom) : clock p=2*p.length+3 := by
  have g := Crossing.dim v
  change Coast.Native.trialBitLength 2 (clock p)=_ at g
  unfold Coast.Native.trialBitLength at g
  omega

theorem encoded (D : TMDesc) {a : Coast.Native.Addr}
    (yes : Coast.Native.decodeTrialBits (k:=2) w (Coast.Native.nativeTrialDecodeState D) x=
      some (.initial a)) : PNPBlueprint.FixedAlternation.NativeSafety.rawInitTagOK w 2 x := by
  have h := (Shore.decode D w x).trans yes
  apply (PNPBlueprint.FixedAlternation.NativeSafety.rawInitTagOK_exact D w 2 x).mpr
  obtain ⟨item,d,g⟩ := Option.map_eq_some_iff.mp h
  cases item with
  | initial b => exact ⟨b,d⟩
  | closure => contradiction
  | forbid => contradiction

theorem cold_failure (off : Bare.Controls (Select.packet M pad) (fun _ => False) C)
    (fail : ¬ demand (Shore.page M pad) C.encode x) : init (Shore.page M pad) x := by
  let P := Select.packet M pad
  have dom : Shore.page M pad∈Shore.dom :=
    PNPBlueprint.FixedAlternation.NativeSafety.uniformCompactDomain_own M pad
  have bad : ¬ Coast.Native.clears P.D P.w P.d P.cfg P.state C x := by
    intro ok
    apply fail
    apply (Shore.applies ..).mpr
    exact ⟨dom,(Shore.worker M pad C x).trans (congrArg (fun b => [b]) ok)⟩
  change ¬Coast.Native.testTrialBits P.D.toTM P.cfg P.d P.w P.state (CoastlineQ.Own.inv P C) x=true at bad
  rw [Coast.Native.testTrialBits] at bad
  cases d : Coast.Native.decodeTrialBits (k:=2) P.w P.state x with
  | none => rw [d] at bad; exact (bad rfl).elim
  | some trial =>
    rw [d] at bad
    cases trial with
    | initial a =>
      have time : clock (Shore.page M pad)=P.w :=
        (clock_width dom).trans (Shore.time_level M pad).symm
      rw [init,time];exact encoded (machine M) d
    | closure t m a v =>
      exact (bad (by
        apply (CoastlineQ.Quant.Stop.transition _ _ _ _ _ _).mpr
        intro act before
        have old := CoastlineQ.NativeJoin.prior_at before Sum.inl (fun _ _ e => e)
          ((Coast.Native.distinctB_correct _).mp act.2.2.1)
        exact ((Bare.unclip off t m a _ (CoastlineQ.Quant.Stop.closureBound d)).mp old).elim)).elim
    | forbid t m a v =>
      apply False.elim
      apply bad
      simp only [Coast.Native.testTrial]
      split
      · have no : CoastlineQ.Own.inv P C t m a v≠true :=
          fun hit => (Bare.unclip off _ _ _ _ (CoastlineQ.Quant.Stop.forbidBound d)).mp hit
        rw [Bool.eq_false_iff.mpr no];rfl
      rfl

end
end KnotRoundTrip.Next.Saturation.Aliases

