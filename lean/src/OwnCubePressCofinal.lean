import OwnCubePressRays

/-! Arbitrarily large original cube scales exhibit complete
two-state blindness, at every positive clock degree, without
padding the constructed input. The extra message must then have
all E bits if it is committed before the column is revealed. -/
namespace CoastlineQ.Own.Cube.OriginCut.Press
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open Coast.Native
open Quant
open scoped Classical
noncomputable section
open PNP.Replay (Square Slot Run Piece Bill)
open PNP.Weaving (Supply)
open PNP.PrefixLanguage (Live)
open Pairs (Input)
open IndexSAT
open Complexity.SAT BarrierRoundTrip

namespace Shared.Binary
namespace NearPower
open VerifierLift.Binary (val signal raw)
variable {u a : ℕ}

theorem outer (n : ℕ) (x y z : Input (3*u)) (p : ℕ)
    (low : 2^p≤n) (upper : 4*n≤5*2^p) (high : length u≤n) :
    val n (VerifierLift.Binary.active (raw (question x z)))=
      val n (VerifierLift.Binary.active (raw (question y z))) := by
  rw [pair_shape,pair_shape]
  apply rays _ _ (frontWord x).length p n (outside (row_size x y) (backWord z)) low
  have small := front_half x
  unfold length at high
  omega

theorem vanish (big : 64≤a) (lo : 2^a≤length u) (gap : 5*a*(length u-2^a)≤2^a)
    (x y z : Input (3*u)) (d : ℕ) (pos : 0<d) :
    signal (question x z) d=signal (question y z) d := by
  obtain ⟨cap,all⟩ := near big lo gap
  by_cases high : a<d
  · rw [quiet x z (cap.trans_lt high),quiet y z (cap.trans_lt high)]
  obtain ⟨low,upper⟩ := all d pos (not_lt.mp high)
  simp only [signal,VerifierLift.Binary.clock,PNP.TriangleSimulation.radius,same_size]
  exact outer _ x y z (a*d) low upper (Nat.le_self_pow pos.ne' _)

theorem frozen (big : 64≤a) (lo : 2^a≤length u) (gap : 5*a*(length u-2^a)≤2^a)
    (x y : Input (3*u)) : codeword x=codeword y := by
  funext i
  exact vanish big lo gap x y _ (i.val+1) (Nat.succ_pos _)

end NearPower

theorem fully_needed {E b : ℕ} (hold : ∀ x y : Input E, codeword x=codeword y) :
    Before E b ↔ E≤b := by
  have size : Fintype.card (Fibre E)=2^E := by
    let f : Input E → Fibre E := fun x => ⟨x,hold _ _⟩
    have inj : Function.Injective f := fun _ _ h => congrArg Subtype.val h
    have a := Fintype.card_le_of_injective _ inj
    have c := Fintype.card_le_of_injective (fun x : Fibre E => x.val) Subtype.val_injective
    have t : Fintype.card (Input E)=2^E := by simp [Input]
    exact (le_antisymm c a).trans t
  rw [precise,size]
  exact Nat.pow_le_pow_iff_right (by decide : 1<2)

theorem all_degrees :
    ∃ K, 2<K ∧ ∀ U, ∃ u≥U, 22≤3*u ∧
      (∀ x y : Input (3*u), record x=record y) ∧
      (∀ x y z : Input (3*u), matching (code x z) (code y z)) ∧
      (∀ b, (After (3*u) b ↔ 1≤b) ∧ (Before (3*u) b ↔ 3*u≤b)) ∧
      ∀ x y : Input (3*u), x≠y →
        code x x∈SAT.language ∧ code y x∉SAT.language ∧
        (∀ k≥K, view k (code x x)≠view k (code y x)) ∧
        ∃ c : PNP.TriangleSimulation.Probe, c∈PNP.TriangleSimulation.inventory K ∧
          3≤c.size ∧ c.answer (request (code x x))≠c.answer (request (code y x)) := by
  obtain ⟨K,high,seen⟩ := Scan.upper
  refine ⟨K,high,fun U => ?_⟩
  let a := max 64 U
  have big : 64≤a := le_max_left _ _
  obtain ⟨u,n,low,gap⟩ := NearPower.choose a big
  have hold := NearPower.frozen big low gap
  have plenty : 22≤3*u := by omega
  refine ⟨u,by unfold a at *;omega,plenty,fun x y => read_iff.mpr (hold x y),
    fun x y => preserves (hold x y),
    fun b => ⟨(price (b:=b) plenty).1,fully_needed hold⟩,fun x y ne => ?_⟩
  exact ⟨(truth ..).mpr rfl,mt (truth ..).mp (Ne.symm ne),fun k cap => seen k cap _ _ _ ne,
    larger (preserves (hold x y) x) (seen K le_rfl _ _ _ ne)⟩
end Shared.Binary

end
end CoastlineQ.Own.Cube.OriginCut.Press
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.Binary.NearPower.vanish
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.Binary.fully_needed
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.Binary.all_degrees
