import VLRawThreshold

/-!
One power of m chosen in advance. An inverse m^m fraction of
tables is sufficient for the test. It is unnecessary to identify the
last surviving table or to obtain a common input for the whole family.
-/
namespace VerifierLift.Raw
noncomputable section
open scoped Classical
open Complexity PNP Replay BarrierRoundTrip
open Single (number pass count)
variable {m d L z : ℕ}

def reserve (m : ℕ) := m^(m^2+5-m)
def allowance (m : ℕ) := reserve m-1

theorem factor (big : 2≤m) :
    0<reserve m ∧ reserve m * m^m=number m ∧ allowance m+3≤number m := by
  have p : 0<reserve m := by unfold reserve;positivity
  have eq : reserve m * m^m=number m := by
    have le : m≤m^2+5 := by rw [pow_two];nlinarith
    rw [reserve,number,← pow_add,Nat.sub_add_cancel le]
  have size : 4≤m^m := le_trans (show 4≤m^2 by
    exact Nat.pow_le_pow_left big 2) (Nat.pow_le_pow_right (by omega) big)
  have a := Nat.mul_le_mul_left (reserve m) size
  refine ⟨p,eq,?_⟩
  unfold allowance
  omega

def no_base (m L : ℕ) := base m L∉allowed m m L (allowance m)
def small (m L : ℕ) := actual m m L<2^target m L (allowance m)

theorem relaxed (big : 2≤m) (L : ℕ) :
    (no_base m L ↔ pass m m L<reserve m) ∧
    (small m L ↔ pass m m L<reserve m) ∧
    (no_base m L ↔ Single.near m m m L) ∧
    (no_base m L ↔ Single.expensive m m m L (Single.bits m)) := by
  obtain ⟨p,e,r⟩ := factor big
  have a : no_base m L ↔ pass m m L<reserve m := by
    rw [no_base,available r,allowance];omega
  have b := reading (allowance m) m m L
  have acc : ¬Single.regular m m m L ↔ pass m m L<reserve m := by
    rw [Single.regular,not_le,Single.tables,← show number m=m^(m^2+5) by rfl,← e]
    exact Nat.mul_lt_mul_right (by positivity)
  refine ⟨a,?_,?_,?_⟩
  · unfold small
    unfold allowance at *
    omega
  · rw [a,Single.close_rank,acc]
  · rw [a,Single.close_price (by unfold Single.bits;omega) (Single.enough _),acc]

theorem margin (eq : P=NP) :
    ∃ B, ∀ m≥B, ∀ L, reserve m ≤ pass m m L := by
  obtain ⟨M,D,_,_,ok⟩ := Single.population eq
  refine ⟨M+D+M^2+5,fun m b L => ?_⟩
  have h := (ok m (by omega) m (by omega) L).1
  exact le_trans (Nat.pow_le_pow_right (by omega)
    (show m^2+5-m≤m^2-M^2 by omega)) h

theorem finite_margin (L : ℕ) : ∃ B, ∀ m≥B, reserve m≤pass m m L := by
  obtain ⟨M,D,_,_,ok⟩ := Single.finite_population L
  refine ⟨M+D+M^2+5,fun m b => ?_⟩
  have h := (ok m (by omega) m (by omega)).1
  exact le_trans (Nat.pow_le_pow_right (by omega)
    (show m^2+5-m≤m^2-M^2 by omega)) h

theorem density :
    (P≠NP ↔ ∀ B, ∃ m≥B, 2≤m ∧ ∃ L, pass m m L<reserve m) ∧
    (P=NP ↔ ∃ B, ∀ m≥B, ∀ L, reserve m≤pass m m L) := by
  have h : P≠NP ↔ ∀ B, ∃ m≥B, 2≤m ∧ ∃ L, pass m m L<reserve m := by
    constructor
    · intro sep B
      obtain ⟨m,lo,b,L,h⟩ := endpoint.2.1.mp sep B
      exact ⟨m,lo,b,L,by rw [(jump b _ _).1.mp h];exact (factor b).1⟩
    · intro hard eq
      obtain ⟨B,h⟩ := margin eq
      obtain ⟨m,b,_,L,g⟩ := hard B
      exact not_lt_of_ge (h m b L) g
  refine ⟨h,margin,?_⟩
  rintro ⟨B,g⟩
  by_contra sep
  obtain ⟨m,b,_,L,u⟩ := h.mp sep B
  exact not_lt_of_ge (g m b L) u

theorem density_criterion :
    (ArithmeticTransfer.SourceTransfer ↔ ∀ B, ∃ m≥B, 2≤m ∧ ∃ L, no_base m L) ∧
    (P≠NP ↔ ∀ B, ∃ m≥B, 2≤m ∧ ∃ L, small m L) ∧
    (∀ L, ∃ B, ∀ m≥B, ¬no_base m L) ∧
    (P≠NP ↔ ∀ B, ∃ m≥B, 2≤m ∧ ∃ L, Single.near m m m L) := by
  have change (p : ℕ → ℕ → Prop)
      (h : ∀ m≥2, ∀ L, p m L ↔ pass m m L<reserve m) :
      P≠NP ↔ ∀ B, ∃ m≥B, 2≤m ∧ ∃ L, p m L := by
    rw [density.1]
    constructor
    · intro g B
      obtain ⟨m,l,b,L,e⟩ := g B
      exact ⟨m,l,b,L,(h _ b _).mpr e⟩
    · intro g B
      obtain ⟨m,l,b,L,e⟩ := g B
      exact ⟨m,l,b,L,(h _ b _).mp e⟩
  refine ⟨Positive.Lap.r1_strength.trans (change no_base (fun _ b _ => (relaxed b _).1)),
    change small (fun _ b _ => (relaxed b _).2.1),fun L => ?_,
    change (fun k l => Single.near k k k l) (fun _ b l =>
      (relaxed b l).2.2.1.symm.trans (relaxed b l).1)⟩
  obtain ⟨B,h⟩ := finite_margin L
  exact ⟨B+2,fun m b => mt (relaxed (by omega : 2≤m) L).1.mp (not_lt.mpr (h _ (by omega)))⟩

end
end VerifierLift.Raw
