import FWSquareFold

/-! Fold opposite opening events into bands. All groups have the same
    number of ordered cells. The tag bound counts only bits beyond an
    already visible group. No fold output is assumed to be free. -/
namespace FinalWeave.SquareMask
open Complexity CoastlineQ.Own CoastlineQ.Own.Cube.OriginCut
open CoastlineQ.Own.Cube.Bundle (Record Process)
open PNP.Replay (Slot)
open SquareInfo (fibre Recover)
open scoped Classical
noncomputable section
variable {E j l w K a b : ℕ} {m : Cube.Machines} {q : Process m}
    {A : TM j} {B : Port.Board E} (r : Record q A l B)

theorem born_lt (x : Idx E) : born r x<2^E := depth_lt r _

theorem group_range (pos : 0<w) (dim : 2^E=2*K*w) (x : Idx E) :
    foldAt r w x<K := by
  have le := born_lt r x
  have twice : 2^E=2*(K*w) := dim.trans (Nat.mul_assoc ..)
  rw [foldAt,Nat.div_lt_iff_lt_mul pos]
  omega

theorem group_size (wide : 0<E) (pos : 0<w) (dim : 2^E=2*K*w)
    (g : ℕ) (lt : g<K) :
    (fibre (foldAt r w) g).card=2*(2^E)*w := by
  have small : 2*((g+1)*w) ≤ 2^E := by
    rw [dim,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right w lt)
  have lo : g*w ≤ (g+1)*w := Nat.mul_le_mul_right w (Nat.le_succ g)
  have same : fibre (foldAt r w) g =
      band r (g*w) ((g+1)*w) ∪ band r (2^E-(g+1)*w) (2^E-g*w) := by
    ext x
    rw [SquareInfo.inside,Finset.mem_union,in_band,in_band,foldAt]
    have bound := born_lt r x
    have criterion (v : ℕ) : v/w=g ↔ g*w≤v ∧ v<(g+1)*w := by
      rw [←Nat.le_div_iff_mul_le pos,←Nat.div_lt_iff_lt_mul pos]
      omega
    rw [criterion]
    omega
  rw [same,folded_size r wide lo small,Nat.succ_mul g w,Nat.add_sub_cancel_left]

theorem fold_cost (wide : 0<E) (pos : 0<w) (dim : 2^E=2*K*w) (many : 0<K) :
    Recover (foldAt r w) b ↔ 2*(2^E)*w≤2^b := by
  rw [SquareInfo.exact (by positivity)]
  constructor
  · intro law
    exact (group_size r wide pos dim 0 many).symm.trans_le (law 0)
  intro bound g
  by_cases lt : g<K
  · exact (group_size r wide pos dim g lt).trans_le bound
  have empty : fibre (foldAt r w) g=∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro x mem
    have h := group_range r pos dim x
    rw [(SquareInfo.inside _ _ _).mp mem] at h
    exact lt h
  simp [empty]

theorem dyadic (few : a<E) :
    let w := 2^(E-(a+1))
    (∀ x, foldAt r w x<2^a) ∧
    (∀ g<2^a, (fibre (foldAt r w) g).card=2^(2*E-a)) ∧
    (∀ b, Recover (foldAt r w) b ↔ 2*E-a≤b) ∧
    (∃ read : ℝ → ℕ, ∀ x, read (at_event r x)=foldAt r w x) := by
  intro w
  have wide : 0<E := by omega
  have pos : 0<w := Nat.two_pow_pos _
  have dim : 2^E=2*2^a*w := by
    unfold w
    rw [Nat.mul_comm 2 (2^a),←pow_succ,←pow_add,show a+1+(E-(a+1))=E by omega]
  have bits : 2*(2^E)*w=2^(2*E-a) := by
    unfold w
    rw [Nat.mul_comm 2 (2^E),←pow_succ,←pow_add,show E+1+(E-(a+1))=2*E-a by omega]
  refine ⟨group_range r pos dim,fun g h => (group_size r wide pos dim g h).trans bits,
    fun b => ?_,from_total r wide w⟩
  rw [fold_cost r wide pos dim (Nat.two_pow_pos _),bits,
    Nat.pow_le_pow_iff_right (by decide : (1:ℕ)<2)]

/-- Conditional transfer to the exact original row locator. Even the
    ideal K-way grouping cannot fit a population bigger than M^2 into
    K groups of M^2/K. The bound here uses the actual population. -/
theorem archive {p : List Bool} {F H : List Bool → List Bool}
    {T : Finset (List Bool)} {n : ℕ}
    (history : CoastlineQ.Own.Cube.Bundle.Trail.Final F H p n T) (hn : 0<n)
    (assignment : Fin n → Idx E) (few : a<E) :
    let g := fun i => foldAt r (2^(E-(a+1))) (assignment i)
    (SquareInfo.Locate F H p T g (2*E-a) ↔
      ∀ y, (fibre g y).card ≤ 2^(2*E-a)) ∧
    (SquareInfo.Locate F H p T g (2*E-a) → n≤(2^E)^2) := by
  intro g
  refine ⟨SquareInfo.locate history hn g _,fun fits => ?_⟩
  have cap : n ≤ 2^a * 2^(2*E-a) := by
    apply SquareInfo.capacity ((SquareInfo.recover_iff history hn g _).mp fits)
    letI : DecidableEq ℕ := fun i k => Classical.propDecidable (i=k)
    rw [←Finset.card_range (2^a)]
    apply Finset.card_le_card
    intro y m
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp m
    exact Finset.mem_range.mpr ((dyadic r few).1 (assignment i))
  rw [←pow_add,show a+(2*E-a)=E*2 by omega,pow_mul] at cap
  exact cap

end
end FinalWeave.SquareMask
#print axioms FinalWeave.SquareMask.group_range
#print axioms FinalWeave.SquareMask.group_size
#print axioms FinalWeave.SquareMask.fold_cost
#print axioms FinalWeave.SquareMask.dyadic
#print axioms FinalWeave.SquareMask.archive
