import VLInventoryPrice

/-! Explicit linear precision. The target is a strict price difference
of two definite, locally readable tensors. No decoder or polynomial-time
candidate program occurs in its definition. -/
namespace VerifierLift.Inventory
noncomputable section
open scoped Classical
open Complexity PNP BarrierRoundTrip
open Source (Word)
open LivePairs (view)
variable {L k : ℕ}

theorem words_bound (L : ℕ) : (words L).card ≤ 2^(2*L+2) := by
  let x := fun t : ↥(words L) => pair t.val (List.replicate (2*(L-t.val.length)) false)
  have sz (t : ↥(words L)) : (x t).length=2*L+2 := by
    have h := letters.mp t.property
    unfold x
    rw [pair_length,List.length_replicate]
    omega
  choose g eq using fun t => Area.recode (x t) (sz t)
  have inj : Function.Injective g := by
    intro t u e
    have same := (eq t).symm.trans ((congrArg List.ofFn e).trans (eq u))
    have h := congrArg pairFst same
    simp only [x,pairFst_pair] at h
    exact Subtype.ext h
  have h := Fintype.card_le_of_injective g inj
  simpa using h

def precision (L : ℕ) := 4*(10*L+18)+9

theorem safe (L : ℕ) : Lattice.Safe (dim (Row L) (Col L)) 1 (precision L) := by
  have a : Fintype.card (Row L)≤2^(4*L+4) := by
    unfold Row
    rw [Fintype.card_coe,domain,Finset.card_product]
    have e := Nat.mul_le_mul (words_bound L) (words_bound L)
    rwa [← pow_add,show 2*L+2+(2*L+2)=4*L+4 by omega] at e
  have b : Fintype.card (Col L)≤2^(6*L+8) := by
    unfold Col
    rw [Fintype.card_prod,Fintype.card_coe (words (L+1))]
    have e := Nat.mul_le_mul a (words_bound (L+1))
    rwa [← pow_add,show 4*L+4+(2*(L+1)+2)=6*L+8 by omega] at e
  have c : Fintype.card (Row L)*Fintype.card (Col L) ≤ 2^(10*L+12) := by
    have e := Nat.mul_le_mul a b
    rwa [← pow_add,show 4*L+4+(6*L+8)=10*L+12 by omega] at e
  have m : dim (Row L) (Col L) ≤ 2^(10*L+18) := by
    have z : Fintype.card (Row L)≤2^(10*L+12) :=
      a.trans (Nat.pow_le_pow_right (by decide) (by omega))
    have p : 1≤ (2:ℕ)^(10*L+12) := Nat.one_le_pow _ _ (by decide)
    rw [show 10*L+18=10*L+12+6 by omega,pow_add 2 (10*L+12) 6]
    simp only [dim,Ports,Port,Place,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,
      Fintype.card_bool,show (2:ℕ)^6=64 by rfl]
    unfold Col at c
    rw [Fintype.card_prod] at c
    omega
  unfold Lattice.Safe
  rw [mul_one]
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ m) 4)).trans
    (Loop.enough _)

/-- The high bill is a minimum too. Quantification below is over
arbitrary joint settlements for the second tensor. -/
def Above (k L d : ℕ) :=
  ∃ u : Joint (first L), u.precise (precision L) ∧
    ∀ v : Joint (second k L), v.precise (precision L) →
      u.cost (precision L)+precision L*d < v.cost (precision L)

theorem comparison (k L d : ℕ) : Above k L d ↔ d<defect k L := by
  obtain ⟨a,b⟩ := (values k L).2.2 _ (safe L)
  have pos : 0<precision L := by unfold precision;omega
  constructor
  · rintro ⟨u,hu,under⟩
    obtain ⟨v,hv,eq⟩ := b.1
    have le := a.2 (show Pay _ _ (u.cost _) from ⟨u,hu,rfl⟩)
    have h := (under v hv).trans_eq eq
    by_contra! ns
    exact not_lt_of_ge (Nat.add_le_add le (Nat.mul_le_mul_left _ ns)) h
  · intro gap
    obtain ⟨u,ok,eq⟩ := a.1
    refine ⟨u,ok,fun v hv => ?_⟩
    rw [eq]
    exact lt_of_lt_of_le (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left gap pos) _)
      (b.2 (show Pay _ _ (v.cost _) from ⟨v,hv,rfl⟩))

theorem expires (hi : 3≤k) (m : ℕ) (x t : Word) :
    view k (q m x t) ≠ view k (v m x t) := by
  intro eq
  let u := delimit (Anchor.board m x) ++ t ++ [true,false,true,false,false,false]
  have a : pair (Anchor.board m x) (opened t)=u++[true,false] := by
    unfold u opened pair
    simp only [List.append_assoc];rfl
  have b : pair (Anchor.board m x) (hidden t)=u++[false,false] := by
    unfold u hidden pair
    simp only [List.append_assoc];rfl
  have same := LivePairs.lower hi eq.symm
  change TriangleSimulation.signature 3 (pair (Anchor.board m x) (opened t)) =
      TriangleSimulation.signature 3 (pair (Anchor.board m x) (hidden t)) at same
  rw [a,b] at same
  exact ReadEnd.signature_ends_ne _ _ same

theorem target :
    (ArithmeticTransfer.SourceTransfer ↔ ∀ k, ∃ L, Above k L 0) ∧
    (P≠NP ↔ ∀ k, ∀ p : Polynomial ℕ, ∀ N, ∃ L≥N, Above k L (p.eval L)) ∧
    (∀ L, ∃ k, ∀ h≥k, ¬ Above h L 0) ∧
    (∀ k≤2, ∀ B, ∃ L≥B, 2^(2*B)≤defect k L) ∧
    (∀ k≥3, ∀ m x t, view k (q m x t) ≠ view k (v m x t)) := by
  simp only [comparison]
  refine ⟨criterion.1,equivalence.symm,?_,infinitely_many,fun _ h => expires h⟩
  intro L
  obtain ⟨k,z⟩ := finite_column L
  exact ⟨k,fun h le => by rw [z h le];omega⟩

end
end VerifierLift.Inventory
