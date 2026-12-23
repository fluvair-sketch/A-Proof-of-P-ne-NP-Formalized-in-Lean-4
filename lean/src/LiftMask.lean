import LiftWorlds

/-! At a power-of-two parent clock, both immediate children are
also invisible to level two, provided the SAME bit is appended to
both parents. This checks the native reports, not a separately padded
surrogate for each child. -/
namespace Elevator
open Complexity LivePairs LiveFork FixedTests
open BarrierRoundTrip
open PNP.TriangleSimulation (signature)
open scoped Classical

theorem below {k u s : ℕ} (lo : u < 2^k) (cap : s < 2^k)
    (subset : s &&& (2^k+u)=s) : s≤u := by
  have zero : s &&& 2^k=0 := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and,Nat.testBit_two_pow]
    by_cases h : k=j
    · subst j;simp [Nat.testBit_lt_two_pow cap]
    · simp [h]
  rw [Nat.add_comm,← Nat.or_two_pow_eq_add_of_lt lo,Nat.and_or_distrib_left,zero,Nat.or_zero] at subset
  have h : s &&& u ≤ u := Nat.and_le_right
  rwa [subset] at h

theorem mask_bound {r R s j : ℕ} (k : ℕ) (power : R=2^k) (room : 4 ≤ R)
    (sm : j+3≤R) (rate : r=R+1 ∨ r=(R+1)^2) (atIndex : 2*s+j+1=r) :
    (s &&& r) ≠ s := by
  intro m
  rcases rate with eq|eq
  · rw [eq,power] at m
    have le := below (k:=k) (u:=1) (s:=s) (by omega) (by omega) m
    omega
  · have big : 4*R ≤ R^2 := by rw [sq];exact Nat.mul_le_mul_right _ room
    have p : R^2=2^(k*2) := by rw [pow_mul,power]
    have sum : r=2^(k*2)+(2*R+1) := by rw [← p,eq];ring
    have lo : 2*R+1<2^(k*2) := by omega
    rw [sum] at m
    have le := below (k:=k*2) (s:=s) lo (by omega) m
    omega

theorem child_same (x a b : W) (d : Bool) (len : a.length=b.length)
    (k : ℕ) (pow : (pair x a).length+2=2^k) :
    view 2 (child (x,a) d) = view 2 (child (x,b) d) := by
  have same : (pair x a).length=(pair x b).length := by rw [pair_length,pair_length,len]
  have A : pair x (a++[d])=pair x a++[d] := (List.append_assoc _ _ _).symm
  have B : pair x (b++[d])=pair x b++[d] := (List.append_assoc _ _ _).symm
  apply MaskedCone.same x (a++[d]) (b++[d]) (by rw [A,B,List.length_append,List.length_append,same])
  intro j small diff r rate s idx
  rw [A,B] at diff
  have before : j < (pair x a).length := by
    by_contra! le
    rw [List.getElem?_append_right le,List.getElem?_append_right (same.symm.le.trans le),same] at diff
    contradiction
  simp only [A,List.length_append,List.length_cons,List.length_nil] at rate
  have cap : 4≤(pair x a).length+2 := by rw [pair_length];omega
  exact mask_bound k pow cap (by omega) (by
    rcases rate with eq|eq
    · left;omega
    · right;rw [eq]) idx

theorem exact_two (x a b : W) (len : a.length=b.length)
    (k : ℕ) (pow : (pair x a).length+2=2^k) :
    EqualReturn.exposed 2 (x,a) = EqualReturn.exposed 2 (x,b) := by
  have same : (pair x a).length=(pair x b).length := by rw [pair_length,pair_length,len]
  exact Prod.ext (PowerCone.paired x a b same k pow) (funext fun d => child_same x a b d len k pow)

end Elevator
#print axioms Elevator.mask_bound
#print axioms Elevator.exact_two
