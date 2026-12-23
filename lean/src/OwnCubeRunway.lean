import OwnBareStar
import OwnCubeMigrate

/-! The original quadratic whole-input certificate already pays for
the true preparation followed by every reached prefix. The short
page contains all size bits plus at least two delimiter bits. No
speed or correctness hypothesis on other inputs is necessary. -/
namespace CoastlineQ.Own.Cube.Runway
open Complexity Complexity.TM
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open Coast.Native (Bits)
open scoped Classical
noncomputable section

variable {k : ℕ} (A : TM k) (pad : ℕ) {t : ℕ} {f : Cfg 1 (machine A).toTM.Q}

theorem whole (cert : Shore.real A pad)
    (path : (machine A).toTM.reachesIn t (Select.packet A pad).cfg f) :
    nativePackedPrepCost (encodeDesc (machine A)).length
      (selfPadded (nativePackedCompilerTM A) pad).length (Shore.total A pad).length + t ≤
      ((selfPadded (nativePackedCompilerTM A) pad).length+1)^2 := by
  let M := nativePackedCompilerTM A
  let x := selfPadded M pad
  obtain ⟨s,c,bound,run,stop,_⟩ := cert
  have all : M.descOfTM.toTM.reachesIn s (M.descOfTM.toTM.initCfg x) (M.descCfg c) := by
    rw [←M.descOfTM_initCfg]
    exact M.descOfTM_reachesIn run
  have start := rawCompiler_checkpoint_run A (Shore.suffix pad)
  have used := M.descOfTM.toTM.reachesIn_trans start path
  exact (M.descOfTM.toTM.reachesIn_le_halt used all ((M.descOfTM_halted c).mpr stop)).trans bound

private theorem padded_bound {n m : ℕ} (fee : 2+m.bits.length≤n) :
    64*(m+1)^2≤2^(2*n+2) := by
  have less := Nat.fromBitsLE_lt_pow_length m.bits
  rw [Nat.fromBitsLE_bits] at less
  have cost := Nat.pow_le_pow_left (show m+1≤2^m.bits.length from less) 2
  apply le_trans (Nat.mul_le_mul_left 64 cost)
  change 2^6*(2^m.bits.length)^2≤2^(2*n+2)
  rw [←pow_mul,←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem fraction (cert : Shore.real A pad)
    (path : (machine A).toTM.reachesIn t (Select.packet A pad).cfg f) :
    64*t≤(Select.packet A pad).d := by
  let m := (selfPadded (nativePackedCompilerTM A) pad).length
  have budget : t≤(m+1)^2 := (Nat.le_add_left _ _).trans (whole A pad cert path)
  have len : (Shore.page A pad).length=2*(encodeDesc (machine A)).length+2+m.bits.length :=
    pair_length _ _
  change 64*t≤Shore.lengthBound A pad
  rw [Migrate.deadline]
  exact (Nat.mul_le_mul_left 64 budget).trans (padded_bound (by omega))

theorem reserve (cert : Shore.real A pad)
    (path : (machine A).toTM.reachesIn t (Select.packet A pad).cfg f) :
    t+2^(2*(Shore.page A pad).length)≤(Select.packet A pad).d := by
  have paid := fraction A pad cert path
  have deadline : (Select.packet A pad).d=2^(2*(Shore.page A pad).length+2) :=
    Migrate.deadline A pad
  rw [pow_add] at deadline
  omega

theorem edge (cert : Shore.real A pad) {r : Bits} (hit : Bare.RealAt A pad t r) :
    t+1+2^(2*(Shore.page A pad).length)≤(Select.packet A pad).d := by
  obtain ⟨_,_,p,s,_⟩ := hit
  exact reserve A pad cert ((machine A).toTM.reachesIn_snoc p s)

theorem real (x : Qualified A) (t : ℕ) (r : Bits) (hit : Bare.RealAt A x.val t r) :
    t+1+length A x≤(Select.packet A x.val).d := by
  have extra : length A x≤2^(2*length A x) :=
    (Nat.le_of_lt Nat.lt_two_pow_self).trans
      (Nat.pow_le_pow_right (by decide) (by omega))
  exact (Nat.add_le_add_left extra _).trans (edge A x.val x.property hit)

theorem all : ∃ N, ∀ x : Qualified A, N≤length A x → ∀ t r,
    Bare.RealAt A x.val t r → t+1+length A x≤(Select.packet A x.val).d :=
  ⟨0,fun x _ => real A x⟩

end
end CoastlineQ.Own.Cube.Runway
#print axioms CoastlineQ.Own.Cube.Runway.whole
#print axioms CoastlineQ.Own.Cube.Runway.fraction
#print axioms CoastlineQ.Own.Cube.Runway.reserve
#print axioms CoastlineQ.Own.Cube.Runway.edge
#print axioms CoastlineQ.Own.Cube.Runway.real
#print axioms CoastlineQ.Own.Cube.Runway.all
