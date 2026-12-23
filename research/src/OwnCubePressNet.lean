import OwnCubePressTimeSpace

/-! One simultaneous spatial and temporal statement. All cuts belong
to the actual encoded words. The price applies to arbitrary correct
deterministic deciders; the all-degree blindness only applies to
the one- and two-state observation family. -/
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
open PNP.TriangleSimulation (Probe inventory)
open Saturation hiding W

def BlindAt (u : ℕ) := ∀ x y : Input (3*u), record x=record y

theorem cofinal :
    ∃ K, 2<K ∧ ∀ U, ∃ u≥U, 22≤3*u ∧ BlindAt u ∧
      (∀ b, (After (3*u) b ↔ 1≤b) ∧ (Before (3*u) b ↔ 3*u≤b)) ∧
      ∀ x y : Input (3*u), x≠y → ∀ k≥K, view k (code x x)≠view k (code y x) := by
  obtain ⟨K,high,sizes⟩ := all_degrees
  refine ⟨K,high,fun U => ?_⟩
  obtain ⟨u,n,wide,all,_,bill,rest⟩ := sizes U
  exact ⟨u,n,wide,all,bill,fun x y ne => (rest x y ne).2.2.1⟩

def Outcome (K u : ℕ) :=
  let N := totalSize (3*u)
  (∀ x y j : Input u,
    matching (code (Cut.grow x) (Cut.grow j)) (code (Cut.grow y) (Cut.grow j))) ∧
  (∀ x y : Input u, x≠y →
    (Cut.input x x∈PNP.PrefixLanguage.language ∧ Cut.input y x∉PNP.PrefixLanguage.language) ∧
    (∀ k≥K, view k (code (Cut.grow x) (Cut.grow x))≠view k (code (Cut.grow y) (Cut.grow x))) ∧
    ∃ c : Probe, c∈inventory K ∧ 3≤c.size ∧
      c.answer (Cut.input x x)≠c.answer (Cut.input y x)) ∧
  (∀ (L : Language), Cut.Reads L u →
    ∀ n (M : TM n) (T S : ℕ → ℕ), M.DecidesInTimeSpace L T S →
      864*u^4≤Multiple.exponent M (S N)*T N ∧
      864^3*N^4≤10176^4*(Multiple.constant M*((S N+1)*T N))^3)

theorem physical (u K : ℕ) (large : 22≤3*u) (same : BlindAt u)
    (seen : ∀ x y : Input (3*u), x≠y → ∀ k≥K, view k (code x x)≠view k (code y x)) :
    Outcome K u := by
  have inject : Function.Injective (Cut.grow (u:=u)) := Pairs.extend_inj (by omega)
  have ties (x y j : Input u) :
      matching (code (Cut.grow x) (Cut.grow j)) (code (Cut.grow y) (Cut.grow j)) :=
    preserves (read_iff.mp (same _ _)) (Cut.grow j)
  refine ⟨ties,fun x y ne => ?_,fun L ok _ _ _ _ run =>
    ⟨Cut.bill ok run,Cut.floor (by omega) ok run⟩⟩
  have disagree := seen (Cut.grow x) (Cut.grow y) (fun e => ne (inject e))
  exact ⟨⟨(Cut.relation _ _).mpr rfl,mt (Cut.relation _ _).mp (Ne.symm ne)⟩,
    disagree,larger (ties x y x) (disagree K le_rfl)⟩

theorem on_original_page {ρ : Polynomial ℕ} {R : Bits → Bits} (test : Second R)
    (contract : Drop.Contract ρ) {j u pad : ℕ} {M : TM j}
    (active : M.qstart≠M.qhalt) (large : 22≤u)
    (rise : 2^u≤(Shore.page M pad).length) :
    ∀ x y : Input (3*u), x≠y →
      Applications M pad ρ R (puzzle x x) (puzzle y x) := by
  have low : 131072≤2^u := (by decide : 131072≤2^17).trans
    (Nat.pow_le_pow_right (by decide) (by omega))
  have fit : 6*(3*u)^2+22*(3*u)≤2^u := by
    have len := enough u large
    rw [byte_count] at len
    nlinarith [Nat.zero_le (u^3)]
  intro x y ne
  exact attach test contract active (low.trans rise) (legal _ _) (legal _ _)
    ((puzzle_size x x).trans (puzzle_size y x).symm)
    ((puzzle_size x x).trans_le (fit.trans rise))
    ((truth ..).mpr rfl) (mt (truth ..).mp (Ne.symm ne))

theorem net :
    (∃ L∈Complexity.P, ∀ u, Cut.Reads L u) ∧
    ∃ K, 2<K ∧ ∀ U, ∃ u≥U, 22≤u ∧ BlindAt u ∧ Outcome K u ∧
      ∀ b, (After (3*u) b ↔ 1≤b) ∧ (Before (3*u) b ↔ 3*u≤b) := by
  obtain ⟨K,high,all⟩ := cofinal
  refine ⟨Cut.test,K,high,fun U => ?_⟩
  obtain ⟨u,n,large,blind,fee,seen⟩ := all (max U 22)
  exact ⟨u,by omega,by omega,blind,physical u K large blind seen,fee⟩
end Shared.Binary

end
end CoastlineQ.Own.Cube.OriginCut.Press
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.Binary.cofinal
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.Binary.on_original_page
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.Binary.net
