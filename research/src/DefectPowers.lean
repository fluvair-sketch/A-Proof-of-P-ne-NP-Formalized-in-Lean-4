import DefectCore

/-! Independent repetition of the occupied slots. Count all input
words, not just the two endpoint fibres once. -/
namespace DefectTensor.Powers
open scoped Classical
noncomputable section

abbrev Tracks (k : ℕ) (s : Bool) := Fin k → ↥(tags False s)

def reversible (k b : ℕ) :=
  Nonempty (Tracks k false ↪ Tracks k true × (Fin b → Bool))

theorem capacity (k b : ℕ) : reversible k b ↔ 20^k ≤ 19^k * 2^b := by
  rw [reversible,Function.Embedding.nonempty_iff_card_le,Fintype.card_prod]
  simp only [Tracks,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,
    (counts False).1,(counts False).2,ite_eq_right (by simp : ¬False),Fintype.card_bool]

/-- Explicit arithmetic encoder after the digits have been packed
in bases 20 and 19. The quotient is the b-bit side information. -/
theorem encode {k b u : ℕ} (room : 20^k ≤ 19^k * 2^b) (valid : u < 20^k) :
    u % 19^k < 19^k ∧ u / 19^k < 2^b ∧
    u % 19^k + 19^k * (u / 19^k) = u := by
  refine ⟨Nat.mod_lt _ (by positivity),?_,Nat.mod_add_div _ _⟩
  rw [Nat.div_lt_iff_lt_mul (by positivity),mul_comm (2^b)]
  exact valid.trans_le room

theorem upper (k : ℕ) : reversible k k := by
  rw [capacity,← mul_pow]
  exact Nat.pow_le_pow_left (by decide) _

/-- Every 14 repetitions already cost more than one extra bit. -/
theorem lower {m b : ℕ} (pos : 0 < m) (ok : reversible (14*m) b) : m < b := by
  rw [capacity,pow_mul,pow_mul] at ok
  by_contra! le
  have lt : ((19:ℕ)^14 * 2)^m < (20^14)^m :=
    Nat.pow_lt_pow_left (by decide) pos.ne'
  rw [mul_pow] at lt
  exact not_le_of_gt lt (ok.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) le)))

theorem unbounded (b : ℕ) : ¬reversible (14*(b+1)) b := by
  intro ok
  have bad := lower (by omega) ok
  omega

theorem thirteen_fourteen :
    reversible 13 1 ∧ ¬reversible 14 1 ∧ reversible 14 2 := by
  simp only [capacity]
  decide

end
end DefectTensor.Powers

#print axioms DefectTensor.Powers.capacity
#print axioms DefectTensor.Powers.encode
#print axioms DefectTensor.Powers.upper
#print axioms DefectTensor.Powers.lower
#print axioms DefectTensor.Powers.unbounded
#print axioms DefectTensor.Powers.thirteen_fourteen
