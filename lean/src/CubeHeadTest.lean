import CubeHeadGuard

/-! The guard fails at exactly the names of a single initial test.
The fact about the premise at the two actual heads is needed for
every hypothetical closure row, even when the requested pair differs. -/
namespace KnotRoundTrip.Next.Saturation.Head
open Complexity Complexity.TM Complexity.CircuitCode
open CoastlineQ CoastlineQ.Own CoastlineQ.Quant Coast.Native
open Feedback.Native (demand)
open scoped Classical
noncomputable section
variable {P : Packet} {C : RawCircuit} {r : W} {j pad : ℕ} {M : TM j}
def startPair (P : Packet) := Slice.heads (viewMeta P.cfg)
def key (P : Packet) (r : W) :=
  decodeTrialBits (k:=2) P.w P.state r=some (.initial (startPair P))

theorem distinct (P : Packet) : distinctB (startPair P)=true := by
  rw [distinctB_correct]
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | contradiction

theorem miss (safe : Stop.safeStart P)
    (room : ∃ n, metaAtMost n (viewMeta P.cfg) ∧ n+P.d<2^P.w)
    (guard : held P C) (r : W) :
    (¬clears P.D P.w P.d P.cfg P.state C r) ↔ key P r := by
  obtain ⟨n,⟨u,t,e⟩,b⟩ := room
  change (¬ testTrialBits P.D.toTM P.cfg P.d P.w P.state (inv P C) r=true) ↔ _
  rw [key,testTrialBits]
  cases raw : decodeTrialBits (k:=2) P.w P.state r with
  | none => simp
  | some trial =>
    cases trial with
    | initial a =>
      have lim : NativeFits P.w 0 (viewMeta P.cfg) a :=
        ⟨Nat.two_pow_pos _,by omega,by omega,by omega,Stop.initialBound raw⟩
      simp only [testTrial,Option.some.injEq,Trial.initial.injEq]
      constructor
      · intro fail
        by_contra diff
        apply fail
        split
        · rename_i v
          exact (guard _ _ _ _ lim).mpr ⟨rfl,diff,fun h => safe h _ v⟩
        rfl
      intro eq
      subst a
      rw [ite_eq_left (distinct P)]
      exact fun hit => ((guard _ _ _ _ lim).mp hit).2.1 rfl
    | closure t m a v =>
      have yes : testTrial P.D.toTM P.cfg P.d (inv P C) (.closure t m a v)=true := by
        apply (Stop.transition ..).mpr
        intro _ prior
        exact (cannot_hold guard (Early.oldFits raw).2 _ (NativeJoin.heads_available prior)).elim
      exact iff_of_false (not_not.mpr yes) (by simp)
    | forbid t m a v =>
      have yes : testTrial P.D.toTM P.cfg P.d (inv P C) (.forbid t m a v)=true := by
        simp only [testTrial]
        split
        · rename_i danger
          have off := forbid (t:=t) guard danger.2.1 danger.2.2.2 (Stop.forbidBound raw)
          rw [Bool.eq_false_iff.mpr off];rfl
        rfl
      exact iff_of_false (not_not.mpr yes) (by simp)

theorem real_test (own : Shore.real M pad)
    (enough : 131072≤(Shore.page M pad).length) :
    ∃ C, Bare.original M pad C ∧
      ∀ r, ¬demand (Shore.page M pad) C.encode r ↔ key (Select.packet M pad) r := by
  let P := Select.packet M pad
  obtain ⟨C,wf,k,guard⟩ := build P (Select.codec M pad).fit
  have ok : Shore.page M pad∈Shore.dom :=
    PNPBlueprint.FixedAlternation.NativeSafety.uniformCompactDomain_own M pad
  have neg : Negative P.D P.w P.d P.cfg := Shore.negative own
  have fee := small (P:=P) (Shore.time_level M pad) enough wf k
  refine ⟨C,⟨wf,fee⟩,fun r => ?_⟩
  rw [demand,Shore.applies,Shore.worker]
  simp only [ok,true_and,List.cons.injEq,and_true]
  exact miss (P:=P) (Raw.start_safe neg) (Select.space M pad) guard r

end
end KnotRoundTrip.Next.Saturation.Head
