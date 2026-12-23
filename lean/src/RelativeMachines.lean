import OracleCompile
import OracleWitness
import OracleWiring
import PNP.ClockBridge
import Mathlib.Algebra.Field.ZMod

/-! A single oracle, with a prescribed side channel. The deterministic
statement uses the actual pinned OracleTM and the polynomial big-O clock.
The witness side is stated directly, since the library only defines the
deterministic oracle model. Both verifiers ignore the input except for
using its length as the exact length of the guessed word. -/
namespace BarrierRoundTrip.Relative
open Complexity OracleDiagonal
open Weave.OddCube (Filling Odd)
open scoped Classical
noncomputable section

abbrev W := List Bool

def fast (B : BooleanOracle) (L : Language) : Prop :=
  ∃ (r d : ℕ) (M : OracleTM r) (t : ℕ → ℕ), BigO t (· ^ d) ∧ M.DecidesInTime B L t

def both (B : BooleanOracle) (L : Language) : Prop :=
  ∃ (V : Bool → OracleTM 0) (ok : Bool → Language),
    (∀ b, (V b).DecidesInTime B (ok b) (fun n => n+12)) ∧
    ∀ x : W, ∃ key : W, key.length = x.length ∧
      ∀ b w, (w.length = x.length ∧ w ∈ ok b) ↔ (x ∈ L ↔ b = true) ∧ w = key

theorem clock {B : BooleanOracle} {L : Language} (h : fast B L) :
    ∃ (r : ℕ) (M : OracleTM r) (c d : ℕ), M.DecidesInTime B L (fun n => c*(n+1)^d) := by
  obtain ⟨r,d,M,t,growth,run⟩ := h
  obtain ⟨e,_,bound⟩ := PNP.ClockBridge.shifted_clock growth
  refine ⟨r,M,2^e,e,fun x => ?_⟩
  obtain ⟨cfg,j,le,rest⟩ := run x
  refine ⟨cfg,j,le.trans ((bound _).trans ?_),rest⟩
  change (x.length + 2)^e ≤ 2^e * (x.length + 1)^e
  rw [← Nat.mul_pow]
  exact Nat.pow_le_pow_left (by omega) e

variable {ι : Type*} {K : ι → Type} [∀ i, Field (K i)]

def target (A : Oracle K) : Language := {x | (A x.length).label = true}

theorem witnesses (i : ι) (D : Wiring.Port K) (A : Oracle K) :
    both (Wiring.read i D A) (target A) := by
  refine ⟨fun b => OracleWitness.machine (Wiring.head b),
    fun b => {w | Wiring.read i D A (Wiring.head b ++ w) = true},
    fun b => OracleWitness.decides _ _,fun x => ?_⟩
  refine ⟨Wiring.key A x.length,List.length_ofFn,fun b w => ?_⟩
  rw [Set.mem_ofPred_eq,Wiring.exact_witness]
  apply and_congr
  · change (A x.length).label = b ↔ ((A x.length).label = true ↔ b = true)
    exact Bool.eq_iff_iff
  · rfl

theorem from_kernel (A : Oracle K) (x : W) {f : Filling} (hf : Odd f) :
    let T := HiddenPanel.panel (A x.length).label (A x.length).word
    (x ∈ target A ↔ HiddenPanel.ShortSpec T) ∧
      (x ∈ target A ↔ LocalNatural.total f (ProjectedDensity.project T) = 1) :=
  ⟨(HiddenPanel.short_panel _ _).symm,(HiddenPanel.outcome hf _ _).symm⟩

/-- D is fixed independently of A. One answer bit can be computed from
one field evaluation, with no computability restriction on the choice of
point. The same A works against all the prescribed channels. -/
theorem common [∀ i, Fintype (K i)] (i : ι) (D : ℕ → Wiring.Port K)
    (one : ∀ j z, (D j z).depth ≤ 1) :
    ∃ A : Oracle K, ∀ j, both (Wiring.read i (D j) A) (target A) ∧
      ¬fast (Wiring.read i (D j) A) (target A) := by
  obtain ⟨A,fail⟩ := OracleCompile.separation_many (fun j => Wiring.joined i (D j))
    (fun j => Wiring.depth i (D j) (one j))
  refine ⟨A, fun j => ⟨witnesses i (D j) A,fun h => ?_⟩⟩
  obtain ⟨r,M,c,d,win⟩ := clock h
  exact fail j r M c d win

/-- The old side oracle U can in particular be a PSPACE-complete base.
Only the new Boolean panel is varied after U is fixed. -/
theorem extend_base (U : BooleanOracle) :
    ∃ (B : BooleanOracle) (L : Language), (∀ z, B (false :: z) = U z) ∧
      both B L ∧ ¬fast B L := by
  let _ : Fact (Nat.Prime 2) := ⟨by decide⟩
  let D : Wiring.Port (fun _ : Unit => ZMod 2) := fun z => .leaf (U z)
  obtain ⟨A,h⟩ := common () (fun _ => D) (fun _ _ => Nat.zero_le _)
  exact ⟨Wiring.read () D A,target A,fun z => rfl,h 0⟩

end
end BarrierRoundTrip.Relative

#print axioms BarrierRoundTrip.Relative.clock
#print axioms BarrierRoundTrip.Relative.witnesses
#print axioms BarrierRoundTrip.Relative.from_kernel
#print axioms BarrierRoundTrip.Relative.common
#print axioms BarrierRoundTrip.Relative.extend_base
