import FWSquareDual

/-! One ordinary opposite-entry observation has no exactly balanced
    first split on the full ordered grid for M >= 4. The count includes
    the full diagonal even when neither slot has opened. -/
namespace FinalWeave.SquareMask
open CoastlineQ.Own.Cube.OriginCut
open PNP.Replay (Slot)
open scoped Classical
noncomputable section
variable {E : ℕ} (S : Finset (Slot E))

def yes : Finset (Cell E) :=
  (S ×ˢ S) ∪ Finset.univ.image (fun i => (i,i))

theorem yes_iff (i j : Slot E) :
    (i,j)∈yes S ↔ Press.mask S i j=1 ∧ Press.mask S j i=1 := by
  by_cases eq : i=j
  · subst j
    simp [yes,Press.mask]
  simp [yes,Press.mask,eq,Ne.symm eq,eq_comm]

theorem yes_count :
    (yes S).card + S.card = S.card^2 + 2^E := by
  let d : Slot E → Cell E := fun i => (i,i)
  have inj : Function.Injective d := fun i j eq => congrArg Prod.fst eq
  have inter : (S ×ˢ S) ∩ Finset.univ.image d=S.image d := by
    ext x
    obtain ⟨i,j⟩ := x
    by_cases eq : i=j
    · subst j; simp [d]
    simp [d,eq,Ne.symm eq]
  have h := Finset.card_union_add_card_inter (S ×ˢ S) (Finset.univ.image d)
  rw [inter,Finset.card_image_of_injective _ inj,Finset.card_product,
      Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin] at h
  rw [pow_two]
  exact h

private theorem no_half (wide : 2≤E) (k : ℕ) (le : k≤2^E) :
    2*(k*k+2^E) ≠ (2^E)*(2^E)+2*k := by
  let M := 2^E
  have big : 4≤M := Nat.pow_le_pow_right (by decide : 0<2) wide
  change 2*(k*k+M) ≠ M*M+2*k
  intro eq
  have a : 2≤k := by
    by_contra! h
    have prod := Nat.mul_le_mul_left M big
    interval_cases k <;> omega
  have small : k<M := by
    by_contra! h
    have ek : k=M := by omega
    rw [ek] at eq
    nlinarith
  have size : 2*(M/2)=M := even_width (by omega : 0<E)
  have v : M ∣ k*(k-1) := by
    refine ⟨M/2-1,?_⟩
    rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_one,Nat.mul_one]
    have h : M*M=2*(M*(M/2)) := by
      calc
        _ = M*(2*(M/2)) := congrArg (M*·) size.symm
        _ = _ := by ring
    omega
  have prime : Prime (2:ℕ) := Nat.prime_two.prime
  by_cases p : 2 ∣ k
  · have d : M ∣ k := prime.pow_dvd_of_dvd_mul_right E (by omega) v
    exact small.not_ge (Nat.le_of_dvd (by omega) d)
  have d : M ∣ (k-1) := prime.pow_dvd_of_dvd_mul_left E p v
  exact (by omega : k-1<M).not_ge (Nat.le_of_dvd (by omega) d)

theorem unbalanced (wide : 2≤E) :
    2*(yes S).card ≠ (2^E)^2 := by
  have size := yes_count S
  have le : S.card ≤ 2^E := by simpa [Slot] using Finset.card_le_univ S
  have bad := no_half wide S.card le
  rw [pow_two] at size ⊢
  omega

theorem overload (wide : 2≤E) {L : ℕ} (left : (yes S).card ≤ L)
    (right : (yes S)ᶜ.card ≤ L) : (2^E)^2 < 2*L := by
  have whole := Finset.card_add_card_compl (yes S)
  rw [Fintype.card_prod,Fintype.card_fin,←pow_two] at whole
  have bad := unbalanced S wide
  omega

end
end FinalWeave.SquareMask
#print axioms FinalWeave.SquareMask.yes_iff
#print axioms FinalWeave.SquareMask.yes_count
#print axioms FinalWeave.SquareMask.unbalanced
#print axioms FinalWeave.SquareMask.overload
