import VLStateWindow

/-!
An explicit easy full-input control. Its correct tables obey the
same two-power upper bound. Yet for all sufficiently large diagonal
state counts they fail the stronger scarcity requirement. This rules
out inferring separation merely from the proved near-maximum rank.
-/
namespace VerifierLift.Relabel
noncomputable section
open scoped Classical
open Complexity PNP.TriangleSimulation LivePairs
open Single (Raw pass pin)
variable {m d : ℕ}

def toy : Language := {z | (pairSnd z).take 1 ≠ [false]}
def toyValue (u : Query) : ℕ := if pair u.1 u.2∈toy then 1 else 0

theorem easy : toy∈P := FPPred.mem_P (FPPred.of_bounded_key
  (take_mem_FP pairSnd_mem_FP (UnaryFn.const 1)) (L:=1)
  (fun _ => List.length_take_le _ _) (fun v => v≠[false]))

theorem toy_at (b : Bool) : toyValue (sample b)=Single.digit b := by
  simp only [toyValue,toy,Set.mem_ofPred_eq,pairSnd_pair]
  cases b <;> rfl

def all (m d : ℕ) :=
  (Finset.univ : Finset (Raw m)).filter (fun p =>
    ∀ u, Single.read (Single.pin d p) u=toyValue u)

theorem strict (h : 2≤m) (d : ℕ) : (all m d).card<partial_limit m := by
  have sub : all m d⊆pairTest m d := by
    intro p hp
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun b => ?_⟩
    exact ((Finset.mem_filter.mp hp).2 (sample b)).trans (toy_at b)
  refine ((Finset.card_le_card sub).trans (pair_bound h d)).trans_lt ?_
  rw [partial_limit,pow_add]
  exact Nat.mul_lt_mul_of_pos_right (Nat.sub_lt (by positivity) (by positivity)) (by positivity)

theorem uniform :
    ∃ M D, 0<M ∧ 0<D ∧ ∀ m≥M, ∀ d≥D, m^(m^2-M^2)≤(all m d).card := by
  obtain ⟨M,D,hm,hd,run⟩ := Single.compile easy
  obtain ⟨t,stable⟩ := run M le_rfl
  refine ⟨M,D,hm,hd,fun k b d c => ?_⟩
  have sub : Finset.univ.image (Single.clone b t) ⊆ all k d := by
    intro p a
    obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp a
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun u => ?_⟩
    rw [Single.same_read]
    simp only [Single.read,stable _ c,Single.digit,decide_eq_true_eq,toyValue]
  have le := Finset.card_le_card sub
  rwa [Finset.card_image_of_injective _ (Single.clones_inj b t),
    Finset.card_univ,Single.fill_size] at le

theorem control :
    ∃ B, ∀ m≥B, VerifierLift.Raw.reserve m≤(all m m).card ∧
      (all m m).card<partial_limit m ∧
      ∀ L≥14, Single.pass m m L<partial_limit m := by
  obtain ⟨M,D,_,_,a⟩ := uniform
  refine ⟨M+D+M^2+5,fun m h => ?_⟩
  have b : 2≤m := by omega
  exact ⟨(Nat.pow_le_pow_right (by omega : 0<m) (show m^2+5-m≤m^2-M^2 by omega)).trans
    (a m (by omega) m (by omega)),strict b _,fun L le => (available b m le).1⟩

end
end VerifierLift.Relabel
