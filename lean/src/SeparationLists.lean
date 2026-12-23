import HiddenTree
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! A possible nonadaptive route back from an implicit table. The list
must separate every pair of opposite labels, not just a chosen pair.
The existence statement has one existential and one universal block.
Whether the list has polynomial length is a mathematical condition. -/
namespace BarrierRoundTrip.SeparationLists
open Finset
open scoped Classical
noncomputable section
variable {C X : Type} {t : ℕ}

def separates (table : C → X → Bool) (tag : C → Bool) (H : Fin t → X) :=
  ∀ a b, tag a ≠ tag b → ∃ i, table a (H i) ≠ table b (H i)

theorem iff_decoder (table : C → X → Bool) (tag : C → Bool) (H : Fin t → X) :
    separates table tag H ↔
      ∃ D : (Fin t → Bool) → Bool, ∀ a, D (table a ∘ H) = tag a := by
  constructor
  · intro hit
    let D := fun z => decide (∃ a, tag a = true ∧ table a ∘ H = z)
    refine ⟨D,fun a => Bool.eq_iff_iff.mpr ?_⟩
    rw [show D (table a ∘ H) = true ↔ _ from decide_eq_true_iff]
    constructor
    · rintro ⟨b,on,eq⟩
      by_contra bad
      obtain ⟨i,ne⟩ := hit a b (by rw [on];exact bad)
      exact ne (congrFun eq.symm i)
    · exact fun ok => ⟨a,ok,rfl⟩
  · rintro ⟨D,h⟩ a b ne
    by_contra! same
    exact ne ((h a).symm.trans ((congrArg D (funext same : table a ∘ H = table b ∘ H)).trans (h b)))

variable [Fintype C] [Fintype X]

def overlap (table : C → X → Bool) (a b : C) :=
  univ.filter (fun x => table a x = table b x)

/-- Union bound by counting ordered lists with repetitions. For an
oppositely labelled pair, at most B^t lists miss the difference. -/
theorem short_if_spread (table : C → X → Bool) (tag : C → Bool) (B t : ℕ)
    (spread : ∀ a b, tag a ≠ tag b → (overlap table a b).card ≤ B)
    (budget : Fintype.card C ^ 2 * B^t < Fintype.card X ^ t) :
    ∃ H : Fin t → X, separates table tag H := by
  let pairs := (univ : Finset (C × C)).filter fun p => tag p.1 ≠ tag p.2
  let bad := fun p : C × C =>
    (univ : Finset (Fin t → ↥(overlap table p.1 p.2))).image
      (fun h => fun i => (h i).val)
  have each (p) (hp : p ∈ pairs) : (bad p).card ≤ B^t := by
    apply Finset.card_image_le.trans
    rw [card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe]
    exact Nat.pow_le_pow_left (spread p.1 p.2 (mem_filter.mp hp).2) _
  have small : (pairs.biUnion bad).card < (univ : Finset (Fin t → X)).card := by
    rw [card_univ,Fintype.card_fun,Fintype.card_fin]
    apply lt_of_le_of_lt _ budget
    apply card_biUnion_le.trans
    apply (Finset.sum_le_sum each).trans
    rw [sum_const,nsmul_eq_mul]
    have pairBound := card_filter_le univ (fun p : C × C => tag p.1 ≠ tag p.2)
    rw [card_univ,Fintype.card_prod,← pow_two] at pairBound
    exact Nat.mul_le_mul_right _ pairBound
  obtain ⟨H,_,good⟩ := exists_mem_notMem_of_card_lt_card small
  refine ⟨H,fun a b ne => ?_⟩
  by_contra! same
  let pick : Fin t → ↥(overlap table a b) :=
    fun i => ⟨H i,mem_filter.mpr ⟨mem_univ _,same i⟩⟩
  exact good (mem_biUnion.mpr ⟨(a,b),mem_filter.mpr ⟨mem_univ _,ne⟩,
    mem_image.mpr ⟨pick,mem_univ _,rfl⟩⟩)

open Weave.OddCube (Corner origin)
open ProjectedDensity (Witness)
open HiddenPanel (panel)

abbrev Pin (n : ℕ) := Corner × Corner × Witness n
abbrev Code (n : ℕ) := Bool × Witness n
def read {n : ℕ} (c : Code n) (x : Pin n) := panel c.1 c.2 x.1 x.2.1 x.2.2

theorem hidden_exact (n t : ℕ) :
    (∃ H : Fin t → Pin n, separates read Prod.fst H) ↔ 2^n ≤ t := by
  constructor
  · rintro ⟨H,hit⟩
    have all (a : Witness n) : ∃ x ∈ univ.image H,
        panel true a x.1 x.2.1 x.2.2 ≠ panel false a x.1 x.2.1 x.2.2 := by
      obtain ⟨i,ne⟩ := hit (true,a) (false,a) (Ne.symm Bool.false_ne_true)
      exact ⟨H i,mem_image.mpr ⟨i,mem_univ _,rfl⟩,ne⟩
    have bound := (HiddenPanel.separating_size _ all).trans Finset.card_image_le
    simpa only [card_univ,Fintype.card_fin] using bound
  · intro size
    have count : Fintype.card (Witness n) = 2^n := by simp [Witness]
    let idx := Fintype.equivFin (Witness n)
    let H := fun i : Fin t => (origin,origin,
      if hi : i.val < Fintype.card (Witness n) then idx.symm ⟨i.val,hi⟩ else (fun _ => false))
    have finds (a : Witness n) : ∃ i, H i = (origin,origin,a) := by
      refine ⟨⟨(idx a).val,lt_of_lt_of_le (idx a).isLt (count.trans_le size)⟩,?_⟩
      simp only [H,dite_eq_left (idx a).isLt,Fin.eta,Equiv.symm_apply_apply]
    have yes (a : Witness n) : read (true,a) (origin,origin,a) = true :=
      (HiddenPanel.unique _ _ _ _ _).mpr ⟨rfl,rfl⟩
    have no (a w : Witness n) : read (false,a) (origin,origin,w) ≠ true :=
      fun e => Bool.false_ne_true ((HiddenPanel.read_one_cell false a).mp ⟨w,e⟩)
    refine ⟨H,?_⟩
    rintro ⟨b,a⟩ ⟨d,y⟩ ne
    cases b <;> cases d
    · exact (ne rfl).elim
    · obtain ⟨i,e⟩ := finds y
      exact ⟨i,by rw [e,yes];exact no _ _⟩
    · obtain ⟨i,e⟩ := finds a
      exact ⟨i,by rw [e,yes];exact (no _ _).symm⟩
    · exact (ne rfl).elim
end
end BarrierRoundTrip.SeparationLists

#print axioms BarrierRoundTrip.SeparationLists.iff_decoder
#print axioms BarrierRoundTrip.SeparationLists.short_if_spread
#print axioms BarrierRoundTrip.SeparationLists.hidden_exact
