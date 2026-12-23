import VLFractionSlots

/-!
Choose a retention threshold one bit above Q^(N-b), with b ≥ 3.
The exact slack above the old qN bill is zero when fewer than b
directions are active, otherwise q(r-b)+1. No separate-error
condition is used. The one-bit step is attained.
-/
namespace VerifierLift.Raw
noncomputable section
open scoped Classical
open PNP Replay Fraction Residue
variable {R : Type} [Fintype R] [DecidableEq R] {E q b n s : ℕ}

def amount (E q r b s : ℕ) := q*2^E + if b≤r then q*(r-b)+s else 0

theorem exact_cost (F : Frame E R) (t : Run E) (same : DefectBill.change t=F.total)
    (limit : F.bounded) (hq : E+1≤q) (hb : 3≤b) (space : b≤2^E) (small : s≤q) :
    IsLeast (Fraction.costs false t q b s) (amount E q (Fintype.card R) b s) := by
  by_cases le : b≤Fintype.card R
  · have h := F.minimum (locked:=false) same hq le small (by omega) (fun _ _ => limit)
    rw [amount,ite_eq_left le,← Nat.add_assoc,← Nat.mul_add]
    have eq : price false E (Fintype.card R) q b s=q*(2^E+(Fintype.card R-b))+s := by
      have p : 2^E-b+Fintype.card R=2^E+(Fintype.card R-b) := by omega
      by_cases z : s=0 <;> simp [price,fee,show b≠1 by omega,show b≠2 by omega,z,p]
    rwa [eq] at h
  · obtain ⟨u,h,_,a⟩ := F.kept_whole t same Finset.univ
    obtain ⟨ok,ret,c⟩ := a q
    rw [Finset.card_univ] at ret c
    rw [Nat.sub_self,add_zero] at c
    have large : keeps u q b s := by
      have l : 2^E-b+1≤2^E-Fintype.card R := by omega
      have p := Nat.mul_le_mul_left q l
      rw [Nat.mul_succ] at p
      exact (Nat.pow_le_pow_right (by decide) (show q*(2^E-b)+s ≤ q*(2^E-Fintype.card R)
        by omega)).trans ret
    rw [amount,ite_eq_right le,add_zero]
    refine ⟨⟨u,⟨h,ok,large,by simp⟩,le_antisymm c (Window.total u hq ok)⟩,?_⟩
    rintro _ ⟨v,f,rfl⟩
    exact Window.total v hq f.2.1

theorem switch (F : Frame E R) (t : Run E) (same : DefectBill.change t=F.total)
    (hq : E+1≤q) :
    Nat.card (shared q (fixed t))=2^(q*(2^E-Fintype.card R)) ∧
    (fixed t).total q=q*2^E ∧ Accurate (fixed t) q := by
  obtain ⟨a,_,_,c,_⟩ := (fixed_spec t).2.2.2.2.2 q
  have d : Clear 0 (DefectBill.change t) := by rw [same];exact F.integral _
  have nil : DefectBill.change t * DefectBill.change t=0 := by rw [same];exact F.nil
  have v : Dual (DefectBill.change t) R := by rw [same];exact F.dual
  have low : Retains (fixed t) q (Fintype.card R) :=
    cancelling _ d (add_zero _) (add_zero _) (by rw [same,F.exact_rank]) q
  exact ⟨le_antisymm (ceiling _ _ rfl d nil v hq a c) low,c,a⟩

theorem fixed_test (F : Frame E R) (t : Run E) (same : DefectBill.change t=F.total)
    (hq : E+1≤q) (space : b≤2^E) :
    keeps (fixed t) q b 1 ↔ Fintype.card R<b := by
  rw [keeps,(switch F _ same hq).1]
  have cap := F.room
  constructor
  · intro h
    have l := exponents h
    by_contra! no
    have z := Nat.mul_le_mul_left q (show 2^E-Fintype.card R≤2^E-b by omega)
    omega
  · intro h
    have z := Nat.mul_le_mul_left q (show 2^E-b+1≤2^E-Fintype.card R by omega)
    rw [Nat.mul_succ] at z
    exact Nat.pow_le_pow_right (by decide) (by omega)

theorem book_to_joint (supply : Weaving.Supply) (t : Run (3*n)) :
    originalCosts supply false t q b s = Fraction.costs false t q b s := by
  ext p
  constructor
  · rintro ⟨v,h,g,y,i,a⟩
    exact ⟨v.toBook,⟨h,g,y,i⟩,a⟩
  · rintro ⟨v,⟨h,g,y,i⟩,a⟩
    exact ⟨BarrierRoundTrip.LapPrice.joint supply v,h,g,y,i,a⟩

end
end VerifierLift.Raw
