import OwnCubePressLabels
import VLBinaryWindow

/-! No extra padding: among the real lengths at scales E=3u,
choose one just beyond a power of two. All relevant positive
degrees remain sufficiently close to their respective powers. -/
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

def length (u : ℕ) := totalSize (3*u)+2

theorem poly (u : ℕ) : length u=2592*u^3+6300*u^2+1212*u+74 := by
  rw [length,byte_count];ring

theorem grow (m n : ℕ) (h : m≤n) : length m≤length n := by
  rw [poly,poly];gcongr

theorem long (a : ℕ) (big : 64≤a) : length (100*a)<2^a := by
  induction a,big using Nat.le_induction with
  | base => rw [poly];decide
  | succ a lo ih =>
    have h : length (100*(a+1))≤2*length (100*a) := by
      rw [poly,poly]
      have first : 64*a≤a^2 := by nlinarith
      have next : 64*a^2≤a^3 := by
        rw [pow_succ a 2]
        exact (Nat.mul_comm 64 (a^2)).trans_le (Nat.mul_le_mul_left _ lo)
      nlinarith
    rw [pow_succ']
    exact h.trans_lt (Nat.mul_lt_mul_of_pos_left ih (by decide))

theorem cost {a u : ℕ} (large : 100*a≤u) :
    5*a*(length (u+1)-length u)≤length u := by
  have delta : length (u+1)-length u=7776*u^2+20376*u+10104 := by
    apply Nat.sub_eq_of_eq_add
    rw [poly,poly];ring
  rw [delta,poly]
  have bound := Nat.mul_le_mul_right (7776*u^2+20376*u+10104) large
  nlinarith [Nat.zero_le (u^3)]

theorem choose (a : ℕ) (big : 64≤a) :
    ∃ u, 100*a<u ∧ 2^a≤length u ∧ 5*a*(length u-2^a)≤2^a := by
  have find : ∃ n, 2^a≤length n := by
    refine ⟨2^a,?_⟩
    rw [poly];omega
  let n := Nat.find find
  have upper : 2^a≤length n := Nat.find_spec find
  have high : 100*a<n := by
    by_contra! le
    exact (long _ big).not_ge (upper.trans (grow _ _ le))
  refine ⟨n,high,upper,?_⟩
  have lower : length (n-1)<2^a := lt_of_not_ge (Nat.find_min find (by unfold n;omega))
  have gap := cost (a:=a) (u:=n-1) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1≤n)] at gap
  exact (Nat.mul_le_mul_left (5*a) (Nat.sub_le_sub_left lower.le _)).trans (gap.trans lower.le)

theorem powers {P L : ℕ} (low : P≤L) (d : ℕ) :
    P*L^d≤P*P^d+d*(L-P)*L^d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have step := Nat.mul_le_mul_right P ih
    have upper := Nat.mul_le_mul_left (d*(L-P)*L^d) low
    have rest := Nat.mul_le_mul_left ((L-P)*L^d) low
    have diff : P+(L-P)=L := Nat.add_sub_of_le low
    calc
      P*L^(d+1) = P*L^d*P+(L-P)*L^d*P := by
        calc
          _ = P*L^d*L := by rw [pow_succ];ring
          _ = P*L^d*(P+(L-P)) := congrArg (P*L^d*·) diff.symm
          _ = _ := by ring
      _ ≤ (P*P^d+d*(L-P)*L^d)*P+(L-P)*L^d*L := Nat.add_le_add step rest
      _ ≤ _ := by rw [pow_succ,pow_succ];nlinarith

theorem close {P L d : ℕ} (p : 0<P) (low : P≤L) (gap : 5*d*(L-P)≤P) :
    4*L^d≤5*P^d := by
  have upper := Nat.mul_le_mul_right (L^d) gap
  have step := powers low d
  apply Nat.le_of_mul_le_mul_left _ p
  nlinarith

theorem near {a u : ℕ} (big : 64≤a) (lo : 2^a≤length u)
    (gap : 5*a*(length u-2^a)≤2^a) :
    (totalSize (3*u)).log2≤a ∧ ∀ d, 0<d → d≤a →
      2^(a*d)≤(length u)^d ∧ 4*(length u)^d≤5*2^(a*d) := by
  have pos := Nat.two_pow_pos a
  constructor
  · by_contra! high
    have bound := (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) high).trans (cap _)
    rw [pow_succ] at bound
    unfold length at *
    have rise := Nat.mul_le_mul_right (totalSize (3*u)+2-2^a) (by omega : 1≤5*a)
    omega
  intro d _ small
  rw [pow_mul]
  exact ⟨Nat.pow_le_pow_left lo _,close pos lo
    ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 5 small)).trans gap)⟩
end NearPower
end Shared.Binary

end
end CoastlineQ.Own.Cube.OriginCut.Press
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.Binary.NearPower.choose
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.Binary.NearPower.close
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.Binary.NearPower.near
