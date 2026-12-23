import VLLocalAccess
import VLBinaryResult

/-!
No label is tested when inserting a data slice. The price of this
one tensor is either 456 or 480 at the fixed precision 24. Its third
port contains a proposed table, a query and one ordinary witness.
The equivalence leaves open existence of a certificate for all k.
-/
namespace VerifierLift.Local
noncomputable section
open scoped Classical
open Complexity PNP BarrierRoundTrip
open Inventory (defect)
variable {k L q : ℕ}

def object (k L : ℕ) := VerifierLift.tensor (accepts k L)
def count (k L : ℕ) := 19 + if 0<defect k L then 1 else 0

theorem dimension (k L : ℕ) : optimum (accepts k L)=count k L := by
  simp only [optimum,flag,count,packet_iff]

theorem actual (k L : ℕ) :
    IsLeast {r | Width (object k L) r} (count k L) ∧
    (∀ q≥7, IsLeast {p | Pay (object k L) q p} (q*count k L)) ∧
    (∀ p : Packet k L, (object k L (.inr p)).rank=19 ∧
      object k L (.inr p)*object k L (.inr p)=1) ∧
    (∃ u : Joint (object k L), u.F=0 ∧ u.Z=extra (accepts k L) ∧
      ∀ q, u.precise q ∧ u.first.price q=q*19 ∧
      u.second.price q=q*(if 0<defect k L then 1 else 0) ∧ u.cost q=q*count k L) := by
  rw [← dimension]
  refine ⟨exact_CP _,fun _ ok => seven _ ok,candidate_full _,?_⟩
  obtain ⟨u,a,b,c⟩ := realize (accepts k L)
  have mark : flag (accepts k L)=(if 0<defect k L then 1 else 0) := by
    simp only [flag,packet_iff]
  rw [← mark]
  exact ⟨u,a,b,c⟩

def High (k L : ℕ) := IsLeast {p | Pay (object k L) 24 p} 480
def Low (k L : ℕ) := IsLeast {p | Pay (object k L) 24 p} 456

theorem high (k L : ℕ) : High k L ↔ 0<defect k L := by
  have z := (actual k L).2.1 24 (by decide)
  rw [count] at z
  constructor
  · intro h
    have e : 480=24*(19+if 0<defect k L then 1 else 0) := IsLeast.unique h z
    by_contra b
    rw [ite_eq_right b] at e
    contradiction
  · intro g
    rw [ite_eq_left g] at z
    exact z

theorem low (k L : ℕ) : Low k L ↔ defect k L=0 := by
  have z := (actual k L).2.1 24 (by decide)
  rw [count] at z
  constructor
  · intro h
    have e : 456=24*(19+if 0<defect k L then 1 else 0) := IsLeast.unique h z
    by_contra b
    rw [ite_eq_left (Nat.pos_of_ne_zero b)] at e
    contradiction
  · intro g
    rw [g,ite_eq_right (Nat.lt_irrefl _)] at z
    exact z

theorem corresponding (k L : ℕ) :
    (High k L ↔ ∃ T u w m, Circuit k L T u w m ∧
      Set.InjOn (LivePairs.view k) ↑T ∧ T.card≤capacity k ∧
      (∑ i∈T,m i)+1≤2^T.card) ∧
    (Low k L ↔ ∃ x, Fits k L x 0) ∧
    (High k L ↔ Inventory.separates k L) ∧
    (High k L ↔ ∀ x e, Fits k L x e → 1≤(2:ℝ)^capacity k*e) := by
  rw [high,low,Inventory.separation]
  refine ⟨sparse k L,(finite_system k L).2.2,Iff.rfl,⟨fun gap _ _ h => forced gap h,?_⟩⟩
  intro h
  by_contra! stop
  have a := h _ _ (upper (Nat.eq_zero_of_le_zero stop))
  norm_num at a

theorem benchmark {k L : ℕ} (le : k≤2) (big : 14≤L) : High k L ∧
    IsLeast {r | Width (object k L) r} 20 := by
  have h := (show 0<1073446916 by decide).trans_le (Inventory.large_box le big)
  exact ⟨(high _ _).mpr h,by simpa only [count,ite_eq_left h] using (actual k L).1⟩

/-- The tensors are fully defined even when the original supply does
    not exist. No conclusion here witnesses a charge below qN. -/
theorem criterion :
    (ArithmeticTransfer.SourceTransfer ↔ ∀ k, ∃ L, High k L) ∧
    (P≠NP ↔ ∀ k, ∃ L, ∃ p : Packet k L, accepts k L p) ∧
    (P=NP ↔ ∃ k, ∀ L, Low k L) ∧
    (P=NP ↔ ∃ k, ∀ L, ∃ x e, Fits k L x e ∧ (2:ℝ)^capacity k * e < 1) := by
  have a := Inventory.criterion
  have h : P≠NP ↔ ∀ k, ∃ L, 0<defect k L :=
    Positive.Lap.r1_strength.symm.trans a.1
  simp only [high,low,packet_iff]
  refine ⟨a.1,h,a.2,?_⟩
  rw [a.2]
  constructor
  · rintro ⟨k,z⟩
    exact ⟨k,fun L => ⟨_,0,upper (z L),by simp⟩⟩
  · rintro ⟨k,z⟩
    refine ⟨k,fun L => ?_⟩
    obtain ⟨x,e,ok,small⟩ := z L
    exact Nat.eq_zero_of_not_pos (fun g => not_lt_of_ge (forced g ok) small)

end
end VerifierLift.Local
