import VLManyScales

/-!
The rank need not be the maximum in the sufficient direction. For
every requested inverse power of the state count it is enough that
some growing diagonal size approach the maximum by less than this
fraction of the number of tables. The analogous price statement uses
the same joint error and allows mixed factors across all pairs.
-/
namespace VerifierLift.Single
noncomputable section
open scoped Classical
open Complexity PNP BarrierRoundTrip
variable {m d L q e : ℕ}

def near (e m d L : ℕ) :=
  ∀ r, Width (populationTensor m d L) r →
    ceiling m*m^e < r*m^e+number m

def expensive (e m d L q : ℕ) :=
  ∀ p, Pay (populationTensor m d L) q p →
    q*ceiling m*m^e < p*m^e+q*number m

theorem comparison :
    ceiling m*m^e < rank m d L*m^e+number m ↔ ¬regular e m d L := by
  rw [← balance m d L,add_mul,add_lt_add_iff_left,regular,tables,not_le]
  rfl

theorem close_rank : near e m d L ↔ ¬regular e m d L := by
  have w := (measurement m d L).1
  exact ⟨fun c => comparison.mp (c _ w.1),fun h r a =>
    (comparison.mpr h).trans_le (Nat.add_le_add (Nat.mul_le_mul_right _ (w.2 a)) le_rfl)⟩

theorem close_price (pos : 0<q) (ok : Many.precision (width m) q) :
    expensive e m d L q ↔ ¬regular e m d L := by
  have w := (measurement m d L).2.1 q ok
  have eq : q*ceiling m*m^e < q*rank m d L*m^e+q*number m ↔ ¬regular e m d L := by
    rw [mul_assoc,mul_assoc q (rank m d L),← Nat.mul_add]
    exact (Nat.mul_lt_mul_left pos).trans comparison
  exact ⟨fun c => eq.mp (c _ w.1),fun h r a =>
    (eq.mpr h).trans_le (Nat.add_le_add (Nat.mul_le_mul_right _ (w.2 a)) le_rfl)⟩

theorem final_criterion :
    (ArithmeticTransfer.SourceTransfer ↔ ∀ e B, ∃ m≥B, 0<m ∧ ∃ L, near e m m L) ∧
    (P≠NP ↔ ∀ e B, ∃ m≥B, 0<m ∧ ∃ L, expensive e m m L (bits m)) ∧
    (P=NP ↔ ∃ e B, ∀ m≥B, ∀ L, ¬near e m m L) ∧
    (∀ L, ∃ e B, ∀ m≥B, ∀ d≥B, ¬near e m d L) ∧
    (P≠NP ↔ ∀ m>0, ∀ d>0, ∃ L, rank m d L=ceiling m) := by
  have h (m d L e : ℕ) : expensive e m d L (bits m) ↔ ¬regular e m d L :=
    close_price (by unfold bits;omega) (enough _)
  simp only [close_rank,h,not_not]
  refine ⟨tail,scarcity.1,scarcity.2,fun L => ?_,?_⟩
  · obtain ⟨M,D,_,_,ok⟩ := finite_population L
    exact ⟨M^2+5,max M D,fun m a d b =>
      (ok _ ((Nat.le_max_left _ _).trans a) _ ((Nat.le_max_right _ _).trans b)).2⟩
  · have z := Positive.Lap.r1_strength.symm.trans equivalent.1
    simpa only [(full _ _ _).1] using z

theorem finite_vs_all :
    (∀ L, ∃ e B, ∀ m≥B, ∀ d≥B,
      ∃ p, Pay (populationTensor m d L) (bits m) p ∧
        p*m^e+bits m*number m ≤ bits m*ceiling m*m^e) ∧
    (P=NP ↔ ∃ e B, ∀ m≥B, ∀ L,
      ∃ p, Pay (populationTensor m m L) (bits m) p ∧
        p*m^e+bits m*number m ≤ bits m*ceiling m*m^e) := by
  have yes (m d L e : ℕ) : ¬near e m d L ↔
      ∃ p, Pay (populationTensor m d L) (bits m) p ∧
        p*m^e+bits m*number m ≤ bits m*ceiling m*m^e := by
    rw [close_rank,← close_price (by unfold bits;omega : 0<bits m) (enough m)]
    simp only [expensive,not_forall,exists_prop,not_lt]
  simpa only [yes] using And.intro final_criterion.2.2.2.1 final_criterion.2.2.1

end
end VerifierLift.Single
