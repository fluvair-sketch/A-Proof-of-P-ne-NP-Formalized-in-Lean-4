import VLInventoryOriginal

/-! Two fully specified input families, no proposed program. The ratio
of the two largest retained class counts at the original minimum price is
2^(q*defect). Its exponent is the three-slice price gap on the same slots.
The last equivalence leaves the unbounded-level step unproved. -/
namespace VerifierLift.Inventory
noncomputable section
open scoped Classical
open PNP Replay Complexity BarrierRoundTrip
variable {k L : ℕ}

theorem cost_bound (V : Relation L) : (liveRows V).card ≤ total L := by
  have r := (exact_counts V).1
  have b := Matrix.rank_le_card_width (incidence V)
  rw [r] at b
  have cap : 2*Fintype.card (Place (Row L) (Col L)) ≤ total L := room L
  omega

theorem two_counts (k L : ℕ) :
    (liveRows (self L)).card=(positive L).card ∧
    (liveRows (shared k L)).card=(positive L).card+defect k L :=
  ⟨counted _ _ (Finset.filter_subset _ _) native,
    (counted _ _ (Finset.filter_subset _ _) (merged k)).trans (size k L)⟩

theorem ratio (k L : ℕ) :
    number (self L)=number (shared k L)*2^(height L*defect k L) := by
  obtain ⟨a,b⟩ := two_counts k L
  have le := cost_bound (shared k L)
  rw [b] at le
  rw [(peak _).2.1,(peak _).2.1,a,b,← pow_add,← Nat.mul_add]
  have eq : total L-(positive L).card=total L-((positive L).card+defect k L)+defect k L := by omega
  rw [eq]

theorem test (k L d : ℕ) :
    number (shared k L)*2^(height L*d)<number (self L) ↔ d<defect k L := by
  have p : 0<number (shared k L) := by rw [(peak _).2.1];positivity
  have q : 0<height L := by unfold height;omega
  rw [ratio k L]
  constructor
  · intro h
    by_contra! le
    exact not_lt_of_ge (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
      (by decide) (Nat.mul_le_mul_left _ le))) h
  · intro h
    exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right (by decide)
      (Nat.mul_lt_mul_of_pos_left h q)) p

def price (V : Relation L) := height L*(total L+(liveRows V).card)
def maximum (V : Relation L) (s : Weaving.Supply) :=
  IsGreatest {z | ∃ u : ArithmeticTransfer.Joint s (scale L), u.run=schedule V ∧
    u.precise (height L) ∧ u.charge (height L)=height L*total L ∧
    Nat.card (Residue.shared (height L) u.toBook)=z} (number V)

theorem envelope (s : Weaving.Supply) (V : Relation L) :
    maximum V s ∧ IsLeast {r | Pay (object V) (height L) r} (price V) := by
  let u := LapPrice.joint s (n:=scale L) (Residue.fixed (schedule V))
  obtain ⟨a,_,_,p,_⟩ := (Residue.fixed_spec (schedule V)).2.2.2.2.2 (height L)
  refine ⟨⟨⟨u,rfl,a,p,rfl⟩,?_⟩,(optimum V).2⟩
  rintro z ⟨v,h,ok,c,eq⟩
  rw [(peak V).2.1]
  exact (peak V).2.2.2 ⟨v.toBook,h,ok,c,eq⟩

theorem common_scale (s : Weaving.Supply) (k L : ℕ) :
    0<scale L ∧ 4*(3*scale L)≤height L ∧
    maximum (self L) s ∧ maximum (shared k L) s ∧
    (Residue.fixed (schedule (self L))).total (height L)=height L*total L ∧
    (Residue.fixed (schedule (shared k L))).total (height L)=height L*total L ∧
    price (shared k L)=price (self L)+height L*defect k L ∧
    number (self L)=number (shared k L)*2^(height L*defect k L) := by
  refine ⟨by unfold scale;omega,by unfold height degree;omega,(envelope s _).1,
    (envelope s _).1,(peak _).1,(peak _).1,?_,ratio _ _⟩
  rw [price,price,(two_counts k L).1,(two_counts k L).2,← Nat.add_assoc,Nat.mul_add]

def separates (k L : ℕ) := number (shared k L)<number (self L)

theorem separation (k L : ℕ) : separates k L ↔ 0<defect k L := by
  unfold separates
  simpa only [Nat.mul_zero,pow_zero,mul_one] using test k L 0

theorem final_criterion :
    (ArithmeticTransfer.SourceTransfer ↔ ∀ k, ∃ L, separates k L) ∧
    (P≠NP ↔ ∀ k, ∀ p : Polynomial ℕ, ∀ B, ∃ L≥B,
      number (shared k L)*2^(height L*p.eval L) < number (self L)) ∧
    (∀ L, ∃ k, ∀ h≥k, number (shared h L)=number (self L)) ∧
    (∀ k≤2, ∀ B, ∃ L≥B, number (shared k L)*2^(height L*2^(2*B))≤number (self L)) := by
  simp only [separation,test]
  refine ⟨criterion.1,equivalence.symm,fun L => ?_,fun k le B => ?_⟩
  · obtain ⟨k,c⟩ := finite_column L
    refine ⟨k,fun h above => ?_⟩
    rw [ratio h L,c h above,Nat.mul_zero,pow_zero,mul_one]
  · obtain ⟨L,large,h⟩ := infinitely_many k le B
    refine ⟨L,large,?_⟩
    rw [ratio k L]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ h))

end
end VerifierLift.Inventory
