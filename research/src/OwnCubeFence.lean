import OwnCubePark

/-! A counterexample to a guarded conjunction is already a
counterexample to the old circuit. In the KEEP case the old input
head must be parked at the real position. This is row-wise and so
works for exactly the same minimal core, with no new tests. -/
namespace CoastlineQ.Own.Cube.Pinned
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next Coast.Native Feedback.Native
open Quant
open NativeJoin (meet)
open Migrate
open scoped Classical
noncomputable section

variable {k : ℕ} (A : TM k) {i j : ℕ} {r : Bits} {C D G : RawCircuit}

def Relevant (i : ℕ) (r : Bits) : Prop :=
  match decode A i r with
  | none => False
  | some (.closure _ m _ _) => allowed A m
  | _ => True

def GoodAt (P : Packet) (H : BoolInv 2 P.D.toTM.Q) (r : Bits) :=
  testTrialBits P.D.toTM P.cfg P.d P.w P.state H r=true

private theorem result (A : TM k) (i : ℕ) (C : RawCircuit) (r : Bits) :
    GoodAt (Select.packet A i) (inv (Select.packet A i) C) r ↔ On A i C r := by
  rw [On,Shore.worker]
  exact ⟨fun h => congrArg (fun z => [z]) h,fun h => (List.cons.inj h).1⟩

set_option maxHeartbeats 750000 in
theorem shield (norm : Reset.marked A)
    (guard : Across.sees (Select.packet A i) (allowed A) (inv (Select.packet A i) D))
    (pass : Relevant A i r → On A i C r) :
    GoodAt (Select.packet A i) (meet (inv (Select.packet A i) C) (inv (Select.packet A i) D)) r := by
  let P := Select.packet A i
  have old : Relevant A i r → GoodAt P (inv P C) r := fun h => (result _ _ _ _).mpr (pass h)
  unfold Relevant at old
  change GoodAt P _ _
  unfold GoodAt testTrialBits at old ⊢
  have d : decode A i r=decodeTrialBits (k:=2) P.w P.state r := rfl
  rw [d] at old
  cases dec : decodeTrialBits (k:=2) P.w P.state r with
  | none => rfl
  | some z =>
    rw [dec] at old
    cases z with
    | initial a =>
      have initOk := old trivial
      simp only [testTrial] at initOk ⊢
      split
      · rename_i h
        rw [ite_eq_left h] at initOk
        exact (Bool.and_eq_true _ _).mpr ⟨initOk,
          (guard _ _ _ _ (Stop.initialBound (P:=P) dec)).mpr (first A i)⟩
      rfl
    | closure t m a v =>
      apply (Stop.transition P _ _ _ _ _).mpr
      intro act before
      obtain ⟨hC,hD⟩ := lift_prior before
      obtain ⟨loc,head⟩ := Early.oldFits (P:=P) dec
      have flag := (guard _ _ _ _ head.2.2.2.2).mp (NativeJoin.heads_available hD)
      rw [Across.fixed head] at flag
      have forced := (Stop.transition P _ _ _ _ _).mp (old flag) act hC
      exact (Bool.and_eq_true _ _).mpr ⟨forced,
        (guard _ _ _ _ loc.2.2.2.2).mpr (step A i norm m v act.2.1 flag)⟩
    | forbid t m a v =>
      have intact := old trivial
      simp only [testTrial] at intact ⊢
      split
      · rename_i g
        rw [ite_eq_left g] at intact
        change (!((inv P C t m a v) && (inv P D t m a v)))=true
        rw [Bool.not_eq_true'] at intact
        rw [intact];rfl
      rfl

theorem outside (hi : 0 < i) (hj : 0<j) :
    ¬Migrate.Across A i j (Park.origin A) := by
  unfold Migrate.Across Park.origin
  omega

theorem transfer (hi : 0 < i) (hj : 0<j) (same : Same A i j) {C : RawCircuit}
    (ok : Relevant A i r) (noInit : ∀ a, decode A i r≠some (.initial a)) :
    On A i C r ↔ On A j C r := by
  unfold Relevant at ok
  unfold On
  cases e : decode A i r with
  | none => rw [(malformed A same C e).1,(malformed A same C e).2]
  | some z =>
    cases z with
    | initial a => exact (noInit a e).elim
    | forbid t m a v => rw [Migrate.forbid A same C e]
    | closure t m a v =>
      rw [e] at ok
      have head : m.inputHead=Park.origin A := ok.1
      rw [Migrate.keep A same C e (by rw [head];exact outside A hi hj)]

theorem transport (norm : Reset.marked A)
    (guard : Across.sees (Select.packet A i) (allowed A) (inv (Select.packet A i) D))
    (rule : inv (Select.packet A i) G=meet (inv (Select.packet A i) C) (inv (Select.packet A i) D))
    (pass : Relevant A i r → demand (Shore.page A i) C.encode r) :
    demand (Shore.page A i) G.encode r := by
  rw [demand_iff,←result,rule]
  exact shield A norm guard fun relevant => (demand_iff A _ _ _).mp (pass relevant)

end
end CoastlineQ.Own.Cube.Pinned
#print axioms CoastlineQ.Own.Cube.Pinned.shield
#print axioms CoastlineQ.Own.Cube.Pinned.transfer
#print axioms CoastlineQ.Own.Cube.Pinned.transport
