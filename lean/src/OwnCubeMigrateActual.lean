import OwnCubeMigrate
import OwnBareStar

/-! A sufficient address bound uniform over all pads of one packet
length. For a genuine transition use the speed of the input head
from the actual checkpoint, with no normalization of the source. -/
namespace CoastlineQ.Own.Cube.Migrate
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next
open Coast.Native (Meta Bits Addr)
open NativeJoin (Old)
open scoped Classical
noncomputable section

variable {k : ℕ} (A : TM k) {i j t : ℕ} {r : Bits}

def radius (n : ℕ) := 2^(n-(2*(encodeDesc (machine A)).length+3))

theorem limit (i : ℕ) (big : 1 < radius A (Shore.page A i).length) :
    radius A (Shore.page A i).length ≤ (encodeDesc (machine A)).length + i := by
  let d := (encodeDesc (machine A)).length
  have packet : (Shore.page A i).length = 2*d+2+(d+i).size := by
    have size : (Shore.page A i).length = 2*d+2+(Shore.total A i).length := pair_length _ _
    rw [size,Shore.total,Shore.suffix,List.length_append,List.length_replicate,
      Nat.size_eq_bits_len]
  unfold radius at big ⊢
  rw [packet] at big ⊢
  change 1 < 2^(2*d+2+(d+i).size-(2*d+3)) at big
  have pos : 0 < (d+i).size := by
    by_contra! h
    rw [show 2*d+2+(d+i).size-(2*d+3)=0 by omega,pow_zero] at big
    omega
  change 2^(2*d+2+(d+i).size-(2*d+3)) ≤ d+i
  exact Nat.lt_size.mp (by omega)

variable (same : (Shore.page A i).length = (Shore.page A j).length) (C : RawCircuit)
include same

theorem common_prefix {m : Meta (machine A).toTM.Q} {a : Addr} {v : Old}
    (dec : decode A i r = some (.closure t m a v))
    (big : 1 < radius A (Shore.page A i).length)
    (head : m.inputHead ≤ radius A (Shore.page A i).length) :
    Shore.rawTest (Shore.page A i) C.encode r = Shore.rawTest (Shore.page A j) C.encode r := by
  have left := limit A i big
  have right := limit A j (same ▸ big)
  rw [← same] at right
  apply keep A same C dec
  unfold Across
  omega

theorem actual (step : Bare.RealAt A i t r) (early : t < min i j) :
    Shore.rawTest (Shore.page A i) C.encode r = Shore.rawTest (Shore.page A j) C.encode r := by
  obtain ⟨z,y,path,_,dec⟩ := step
  have h := (machine A).toTM.input_head_reachesIn_bound path
  change z.input.head ≤ (encodeDesc (machine A)).length+1+t at h
  apply keep A same C (m:=Coast.Native.viewMeta z) (a:=Slice.heads (Coast.Native.viewMeta y))
    (v:=Slice.fields z y) (t:=t) dec
  change ¬ Across A i j z.input.head
  unfold Across
  omega

theorem actual_length (step : Bare.RealAt A i t r)
    (early : (encodeDesc (machine A)).length+1+t ≤ radius A (Shore.page A i).length)
    (big : 1 < radius A (Shore.page A i).length) :
    Shore.rawTest (Shore.page A i) C.encode r = Shore.rawTest (Shore.page A j) C.encode r := by
  have left := limit A i big
  have right := limit A j (same ▸ big)
  rw [← same] at right
  exact actual A same C step (by omega)

end
end CoastlineQ.Own.Cube.Migrate
#print axioms CoastlineQ.Own.Cube.Migrate.common_prefix
#print axioms CoastlineQ.Own.Cube.Migrate.actual
#print axioms CoastlineQ.Own.Cube.Migrate.actual_length
