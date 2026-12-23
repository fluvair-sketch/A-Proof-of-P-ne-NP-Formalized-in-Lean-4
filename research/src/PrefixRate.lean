import PrefixResidual

/-! A uniform upper bound on the number of bits needed to index the
distinct rows of the truncated right-context relation at all bit cuts. -/
namespace Elevator.Residual
open VerifierLift.Count PrefixParse
open scoped Classical
noncomputable section
variable {L m : ℕ}

theorem scale (size : L≤m^4) : L+1 ≤ 2^(4*m) := by
  rw [Nat.mul_comm 4,pow_mul]
  exact Nat.succ_le_of_lt (lt_of_le_of_lt size (Nat.pow_lt_pow_left Nat.lt_two_pow_self (by decide)))

theorem ends (size : L≤m^4) : Fintype.card (Tip L) ≤ 2^(12*m+4) := by
  have h := scale size
  have u : Fintype.card (Token L)≤2^(4*m+1) := by
    rw [show Fintype.card (Token L)=(L+1)*2 by simp [Token],pow_succ]
    exact Nat.mul_le_mul_right 2 h
  have v : Fintype.card (Triple L) ≤ 2^(12*m+3) := by
    simp only [Triple,Token,Fintype.card_prod] at u ⊢
    apply (Nat.mul_le_mul u (Nat.mul_le_mul u u)).trans
    rw [←pow_add,←pow_add,show 4*m+1+(4*m+1+(4*m+1))=12*m+3 by omega]
  have j : Fintype.card (Fin (L+1))≤2^(12*m+3) :=
    (Fintype.card_fin _).trans_le (h.trans (Nat.pow_le_pow_right (by decide) (by omega)))
  change Fintype.card (Triple L ⊕ Fin (L+1)) ≤ _
  rw [Fintype.card_sum,show 12*m+4=12*m+3+1 by omega,pow_succ,Nat.mul_two]
  exact Nat.add_le_add v j

theorem number (pos : 0<m) (size : L≤m^4) :
    Fintype.card (Tags L) ≤ 2^(4*m^3+20*m+5) := by
  have a : Fintype.card ↥(allowed L) ≤ 2^(4*m^3) := by
    rw [Fintype.card_coe]
    exact constraints pos size
  have u : Fintype.card (Fin (L+1)) ≤ 2^(4*m) := (Fintype.card_fin _).trans_le (scale size)
  have n := Nat.mul_le_mul a (Nat.mul_le_mul u (Nat.mul_le_mul (ends size) u))
  rw [← pow_add,← pow_add,← pow_add,
    show 4*m^3+(4*m+(12*m+4+4*m))=4*m^3+20*m+4 by omega] at n
  simp only [Tags,Fintype.card_option,Fintype.card_prod]
  rw [show 4*m^3+20*m+5=4*m^3+20*m+4+1 by omega,pow_succ,Nat.mul_two]
  exact Nat.add_le_add n (Nat.two_pow_pos _)

theorem ceiling (pos : 0<m) (size : L≤m^4) : Capacity L (4*m^3+20*m+5) :=
  enough (number pos size)

end
end Elevator.Residual
#print axioms Elevator.Residual.ceiling
