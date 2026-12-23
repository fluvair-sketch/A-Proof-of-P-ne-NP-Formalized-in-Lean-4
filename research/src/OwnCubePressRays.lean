import OwnCubePressPowers

/-! At the selected lengths the affine probes depend on two outer
intervals. Neither interval reaches the row data. This step concerns
an individual degree; decimation takes care of all higher degrees. -/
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
open VerifierLift.Binary (val flow raw)
variable {E : ℕ}

theorem typed_part {φ : CNF} (ok : φ.Is3CNF) (k : ℕ) : (Fan.part k φ).Is3CNF := by
  induction φ generalizing k with
  | nil =>
    rw [Fan.part_nil];intro c h;obtain rfl := List.mem_singleton.mp h;rfl
  | cons c tail ih =>
    obtain ⟨width,g⟩ := CNF.is3CNF_cons.mp ok
    obtain ⟨a,b,c,rfl⟩ := Fan.triple width
    rw [Fan.part_cons,CNF.is3CNF_cons,CNF.is3CNF_cons]
    exact ⟨rfl,rfl,ih g _⟩

theorem back_size (x : Input E) :
    (backWord x).length=48*E^3+354*E^2+202*E+44 := by
  have norm : (units x).encode.length=3*E^2+11*E := by
    rw [units,Feasible.Pins.extra,List.length_ofFn,pins_size]
  rw [backWord,back,right,List.length_append,doubleBits_length,shifted (typed_part (typed x) _),
    Fan.split_size (typed x),size_part (typed x),norm,size,fresh_start]
  simp only [List.length_cons,List.length_nil]
  ring

theorem front_half (x : Input E) : 2*(frontWord x).length≤totalSize E := by
  have eq := same_size x x
  rw [pair_shape,List.length_append,back_size,byte_count] at eq
  rw [byte_count]
  nlinarith [Nat.zero_le (E^2)]

theorem outside {a b : Bits} (size : a.length=b.length) (p : Bits) (i : ℤ)
    (off : i≤0 ∨ (a.length:ℤ) < i) :
    VerifierLift.Binary.active (a++p) i=VerifierLift.Binary.active (b++p) i := by
  cases i with
  | negSucc _ => rfl
  | ofNat i =>
    cases i with
    | zero => rfl
    | succ i =>
      change (↑(i+1:ℕ):ℤ)≤0 ∨ (a.length:ℤ)<(↑(i+1:ℕ):ℤ) at off
      have high : a.length ≤ i := by omega
      simp only [VerifierLift.Binary.active,PNP.TriangleSimulation.symbolAt,
        List.getElem?_append_right high,List.getElem?_append_right (show b.length ≤ i by omega),size]

theorem advance (x : ℤ → Fin 2) (m n : ℕ) (i : ℤ) :
    flow x (m+n) i=flow (flow x n) m i := by
  induction m generalizing i with
  | zero => rw [Nat.zero_add,flow]
  | succ m ih =>
    rw [Nat.succ_add,flow,flow,VerifierLift.Binary.next,VerifierLift.Binary.next,ih,ih]

theorem local_output (x y : ℤ → Fin 2) (n : ℕ) (i : ℤ)
    (same : ∀ j, i-(n:ℤ)≤j → j ≤ i+(n:ℤ) → x j=y j) : flow x n i=flow y n i := by
  induction n generalizing i with
  | zero => exact same i (by simp) (by simp)
  | succ n ih =>
    rw [flow,flow,VerifierLift.Binary.next,VerifierLift.Binary.next]
    exact congrArg₂ (·+·) (ih _ (fun j l h => same j (by omega) (by omega)))
      (ih _ (fun j l h => same j (by omega) (by omega)))

theorem rays (x y : ℤ → Fin 2) (w a n : ℕ)
    (eq : ∀ i, i≤0 ∨ (w:ℤ) < i → x i=y i)
    (power : 2^a≤n) (gap : w+n<2*2^a) : val n x=val n y := by
  have split (v : ℤ → Fin 2) : val n v=
      flow v (n-2^a) (-((2^a:ℕ):ℤ))+flow v (n-2^a) ((2^a:ℕ):ℤ) := by
    have e := advance v (2^a) (n-2^a) 0
    rw [Nat.add_sub_of_le power] at e
    exact e.trans (VerifierLift.Binary.power a _)
  rw [split,split]
  exact congrArg₂ (·+·) (local_output x y _ _ (fun i _ h => eq i (.inl (by omega))))
    (local_output x y _ _ (fun i l _ => eq i (.inr (by omega))))

end Shared.Binary

end
end CoastlineQ.Own.Cube.OriginCut.Press
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.Binary.back_size
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.Binary.front_half
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.Binary.rays
