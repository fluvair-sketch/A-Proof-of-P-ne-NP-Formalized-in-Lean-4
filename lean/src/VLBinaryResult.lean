import VLBinaryCover
import VLBinarySize

/-! Exact full-box defect at the complete levels 0, 1, and 2.
No level-three numerical result is imported by this file. -/
namespace VerifierLift.Inventory
noncomputable section
open LivePairs (Query yes)
open PNP

theorem binary_defect {k L : ℕ} (lo : k≤2) (e : L=14) :
    (domain L).card=1073676289 ∧ (positive L).card=229373 ∧
    enlarged k L=domain L ∧ defect k L=1073446916 := by
  obtain ⟨a,b⟩ := Census.total e
  have c := Binary.saturated lo e
  have z := size k L
  rw [c,a,b] at z
  exact ⟨a,b,c,by omega⟩

theorem binary_prices {k L : ℕ} (lo : k≤2) (e : L=14) :
    price (shared k L)=price (self L)+height L*1073446916 ∧
    number (self L)=number (shared k L)*2^(height L*1073446916) := by
  rw [← (binary_defect lo e).2.2.2,ratio]
  rw [price,price,(two_counts k L).1,(two_counts k L).2,← Nat.add_assoc,Nat.mul_add]
  exact ⟨rfl,rfl⟩

theorem large_box {k L : ℕ} (lo : k≤2) (e : 14≤L) : 1073446916≤defect k L :=
  (binary_defect lo (L:=14) rfl).2.2.2.ge.trans ((monotone k L).1 e)

end
end VerifierLift.Inventory
