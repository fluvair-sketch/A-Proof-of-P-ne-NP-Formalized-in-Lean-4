import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Log
import Mathlib.Data.Set.Card
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.RingTheory.Finiteness.Cardinality

/-!
# One list bound for all readable directions

The report need not be linear. Its readable space is the annihilator of the
span of within-fiber differences. An edge `(i,v)` means that this space
contains the functional `M ↦ v (M (1,i))`, with `i` and `v` both nonzero.
Each edge may have its own decoder, but all use the very same report.

For the mixed bound, contract every functional against one test vector `y`.
An edge with `v y = 1` contributes its whole word to the image; one with
`v y = 0` belongs to the kernel. This rank split avoids counting separately
for every direction, and works even when one index has several directions.
-/

noncomputable section

namespace PNP.MixedDirections

open Module (finrank)

abbrev F := ZMod 2

private theorem card_space (A : Type*) [AddCommGroup A] [Module F A] [FiniteDimensional F A] :
    Nat.card A = 2 ^ finrank F A := by
  rw [Module.natCard_eq_pow_finrank (K := F), Nat.card_eq_fintype_card, ZMod.card]

private theorem bit_cases (a : F) : a = 0 ∨ a = 1 := by
  rw [← ZMod.val_eq_zero a, ← ZMod.val_eq_one (by decide : 1 < 2) a]
  have h := ZMod.val_lt a
  omega

section Observation

variable {A H : Type*} [AddCommGroup A] [Module F A]

/-- Subtraction is addition in characteristic two. -/
def differences (C : A → H) : Submodule F A :=
  Submodule.span F {z | ∃ a b, C a = C b ∧ a - b = z}

/-- All readable linear functionals, not just the rank-one functionals. -/
def readable (C : A → H) : Submodule F (Module.Dual F A) :=
  (differences C).dualAnnihilator

theorem mem_readable_iff (C : A → H) (f : Module.Dual F A) :
    f ∈ readable C ↔ ∀ a b, C a = C b → f a = f b := by
  rw [readable, Submodule.mem_dualAnnihilator]
  constructor
  · intro h a b hab
    have hz := h (a - b) (Submodule.subset_span ⟨a, b, hab, rfl⟩)
    exact sub_eq_zero.mp ((map_sub f a b).symm.trans hz)
  · intro h
    have hle : differences C ≤ LinearMap.ker f := by
      apply Submodule.span_le.mpr
      rintro _ ⟨a, b, hab, rfl⟩
      change f (a - b) = 0
      rw [map_sub, h a b hab, sub_self]
    exact fun _ hz => LinearMap.mem_ker.mp (hle hz)

/-- The decoder is quantified separately for each functional. -/
theorem mem_readable_iff_decoder (C : A → H) (f : Module.Dual F A) :
    f ∈ readable C ↔ ∃ decode : H → F, ∀ a, decode (C a) = f a := by
  classical
  rw [mem_readable_iff]
  constructor
  · intro h
    refine ⟨fun c => if hc : ∃ a, C a = c then f (Classical.choose hc) else 0, ?_⟩
    intro a
    have ha : ∃ b, C b = C a := ⟨a, rfl⟩
    change (if hc : ∃ b, C b = C a then f (Classical.choose hc) else 0) = f a
    rw [dite_eq_left ha]
    exact h _ _ (Classical.choose_spec ha)
  · rintro ⟨decode, hd⟩ a b hab
    rw [← hd a, ← hd b, hab]

/-- Each realized report maps to a single coset, and every coset occurs. -/
theorem pow_rank_le_reports [FiniteDimensional F A] (C : A → H) :
    2 ^ finrank F (readable C) ≤ (Set.range C).ncard := by
  let D := differences C
  let rep (c : Set.range C) := Classical.choose c.property
  have hrep (c : Set.range C) : C (rep c) = c.val := Classical.choose_spec c.property
  have hsurj : Function.Surjective (fun c : Set.range C => D.mkQ (rep c)) := by
    intro q
    obtain ⟨a, rfl⟩ := D.mkQ_surjective q
    let c : Set.range C := ⟨C a, a, rfl⟩
    refine ⟨c, (Submodule.Quotient.eq D).mpr ?_⟩
    exact Submodule.subset_span ⟨rep c, a, hrep c, rfl⟩
  have : Finite A := Module.finite_of_finite F
  have : Finite (Set.range C) := (Set.finite_range C).to_subtype
  calc
    2 ^ finrank F (readable C) = 2 ^ finrank F (A ⧸ D) :=
      congrArg (fun r : ℕ => (2 : ℕ) ^ r) (Subspace.quotEquivAnnihilator D).finrank_eq.symm
    _ = Nat.card (A ⧸ D) := (card_space _).symm
    _ ≤ (Set.range C).ncard := Nat.card_le_card_of_surjective _ hsurj

/-- Any collection of linear bits decoded from `C` shares this budget. -/
theorem pow_span_le [FiniteDimensional F A] (C : A → H) (B : Set (Module.Dual F A))
    (hB : ∀ f ∈ B, ∃ decode : H → F, ∀ a, decode (C a) = f a) :
    2 ^ finrank F (Submodule.span F B) ≤ (Set.range C).ncard := by
  have hle : Submodule.span F B ≤ readable C :=
    Submodule.span_le.mpr (fun f hf => (mem_readable_iff_decoder C f).mpr (hB f hf))
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) (Submodule.finrank_mono hle)).trans
    (pow_rank_le_reports C)

end Observation

section Words

variable {I : Type*} [AddCommGroup I] [Module F I]

/-- Homogenization of an index. -/
def word (i : I) : F × I := (1, i)

def wordSpan (S : Set I) : Submodule F (F × I) := Submodule.span F (word '' S)

theorem word_mem {S : Set I} {i : I} (hi : i ∈ S) : word i ∈ wordSpan S :=
  Submodule.subset_span ⟨i, hi, rfl⟩

variable [FiniteDimensional F I]

/-- The affine dimension is the rank of the span of pairwise differences.
A nonempty first-coordinate-one slice loses at least one linear dimension. -/
theorem affine_drop {S : Set I} (hne : S.Nonempty) :
    1 + finrank F (vectorSpan F S) ≤ finrank F (wordSpan S) := by
  obtain ⟨a, ha⟩ := hne
  let T := wordSpan S ⊓ LinearMap.ker (LinearMap.fst F F I)
  have hlt : T < wordSpan S := by
    refine lt_of_le_not_ge inf_le_left (fun h => ?_)
    have hz : (1 : F) = 0 := (h (word_mem ha)).2
    exact one_ne_zero hz
  have hd : vectorSpan F S ≤ T.map (LinearMap.snd F F I) := by
    rw [vectorSpan_eq_span_vsub_set_right F ha, Submodule.span_le]
    rintro _ ⟨b, hb, rfl⟩
    refine ⟨word b - word a, ⟨(wordSpan S).sub_mem (word_mem hb) (word_mem ha), ?_⟩, rfl⟩
    change (1 : F) - 1 = 0
    exact sub_self _
  have hdim := (Submodule.finrank_mono hd).trans (Submodule.finrank_map_le _ T)
  have hstrict := Submodule.finrank_lt_finrank_of_lt hlt
  omega

/-- Translate by one listed point to inject the list into its direction space. -/
theorem ncard_le_affine (S : Set I) : S.ncard ≤ 2 ^ finrank F (vectorSpan F S) := by
  by_cases hn : S.Nonempty
  · obtain ⟨a, ha⟩ := hn
    let shift (i : S) : vectorSpan F S := ⟨i.val - a, vsub_mem_vectorSpan F i.property ha⟩
    have hinj : Function.Injective shift := by
      intro i j hij
      exact Subtype.ext (sub_left_inj.mp (congrArg Subtype.val hij))
    have : Finite I := Module.finite_of_finite F
    rw [← card_space (vectorSpan F S)]
    exact Nat.card_le_card_of_injective shift hinj
  · rw [Set.not_nonempty_iff_eq_empty.mp hn, Set.ncard_empty]
    exact Nat.zero_le _

theorem ncard_le_of_wordSpan {S : Set I} {r : ℕ} (hr : finrank F (wordSpan S) ≤ r) :
    S.ncard ≤ 2 ^ (r - 1) := by
  by_cases hn : S.Nonempty
  · have h := (affine_drop hn).trans hr
    exact (ncard_le_affine S).trans (Nat.pow_le_pow_right (by decide) (by omega))
  · rw [Set.not_nonempty_iff_eq_empty.mp hn, Set.ncard_empty]
    exact Nat.zero_le _

end Words

/-- Rank-nullity on a subspace, with the kernel taken in the ambient space.
Keep this independent of the particular dual space and contraction. -/
private theorem restricted_rank {U V : Type*} [AddCommGroup U] [Module F U]
    [AddCommGroup V] [Module F V] [FiniteDimensional F U]
    (S : Submodule F U) (p : U →ₗ[F] V) :
    finrank F (LinearMap.range (p.comp S.subtype)) +
      finrank F (S ⊓ LinearMap.ker p : Submodule F U) ≤ finrank F S := by
  let q := p.comp S.subtype
  have h : S ⊓ LinearMap.ker p ≤ (LinearMap.ker q).map S.subtype := by
    intro x hx
    exact ⟨⟨x, hx.1⟩, hx.2, rfl⟩
  have hk := (Submodule.finrank_mono h).trans
    (Submodule.finrank_map_le S.subtype (LinearMap.ker q))
  exact (Nat.add_le_add_left hk (finrank F (LinearMap.range q))).trans
    (LinearMap.finrank_range_add_finrank_ker q).le

/-- All linear maps are addresses; `I` is the index space, `Y` the output space. -/
abbrev Address (I Y : Type*) [AddCommGroup I] [Module F I] [AddCommGroup Y] [Module F Y] :=
  (F × I) →ₗ[F] Y

section Graph

variable {I Y : Type*} [AddCommGroup I] [Module F I] [AddCommGroup Y] [Module F Y]

/-- The code bit, regarded as a linear functional on the full address space. -/
def lift (i : I) (v : Module.Dual F Y) : Module.Dual F (Address I Y) where
  toFun M := v (M (word i))
  map_add' M N := map_add v (M (word i)) (N (word i))
  map_smul' c M := map_smul v c (M (word i))

/-- Incidence in the subspace of coefficients. -/
def Edge (L : Submodule F (Module.Dual F (Address I Y))) (i : I) (v : Module.Dual F Y) : Prop :=
  i ≠ 0 ∧ v ≠ 0 ∧ lift i v ∈ L

/-- Projection to indices, with no choice of a common decoder or direction. -/
def indices (L : Submodule F (Module.Dual F (Address I Y))) : Set I :=
  {i | ∃ v, Edge L i v}

/-- Two directions can occur even at the same index. -/
def Mixed (L : Submodule F (Module.Dual F (Address I Y))) : Prop :=
  ∃ i j v u, Edge L i v ∧ Edge L j u ∧ v ≠ u

theorem edge_iff_decoder {H : Type*} (C : Address I Y → H) (i : I) (v : Module.Dual F Y) :
    Edge (readable C) i v ↔
      i ≠ 0 ∧ v ≠ 0 ∧ ∃ decode : H → F, ∀ M, decode (C M) = v (M (word i)) := by
  exact and_congr_right fun _ => and_congr_right fun _ => mem_readable_iff_decoder C (lift i v)

variable [FiniteDimensional F I]

/-- Test the coefficient on all rank-one addresses `w ↦ φ(w) • y`.
The resulting functional on the dual is identified with a word. -/
def contract (y : Y) : Module.Dual F (Address I Y) →ₗ[F] (F × I) :=
  let probe : Module.Dual F (F × I) →ₗ[F] Address I Y :=
    { toFun := fun φ => φ.smulRight y
      map_add' := fun φ ψ => LinearMap.ext fun w => add_smul (φ w) (ψ w) y
      map_smul' := fun c φ => LinearMap.ext fun w => mul_smul c (φ w) y }
  (Module.evalEquiv F (F × I)).symm.toLinearMap.comp probe.dualMap

theorem contract_lift (y : Y) (i : I) (v : Module.Dual F Y) :
    contract y (lift i v) = v y • word i := by
  apply (Module.evalEquiv F (F × I)).injective
  unfold contract
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  apply LinearMap.ext
  intro φ
  change v (φ (word i) • y) = φ (v y • word i)
  rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]

variable (L : Submodule F (Module.Dual F (Address I Y)))

private def front (y : Y) : Submodule F (F × I) :=
  LinearMap.range ((contract y).comp L.subtype)

private def back (y : Y) : Submodule F (Module.Dual F (Address I Y)) :=
  L ⊓ LinearMap.ker (contract y)

private def slice (y : Y) : Set I := {i | word i ∈ front L y}

private theorem on_mem {i : I} {v : Module.Dual F Y} (e : Edge L i v) {y : Y} (h : v y = 1) :
    i ∈ slice L y := by
  refine ⟨⟨lift i v, e.2.2⟩, ?_⟩
  change contract y (lift i v) = word i
  rw [contract_lift, h, one_smul]

private theorem off_mem {i : I} {v : Module.Dual F Y} (e : Edge L i v) {y : Y} (h : v y = 0) :
    i ∈ indices (back L y) := by
  refine ⟨v, e.1, e.2.1, e.2.2, ?_⟩
  change contract y (lift i v) = 0
  rw [contract_lift, h, zero_smul]

private theorem cover (y : Y) : indices L ⊆ slice L y ∪ indices (back L y) := by
  rintro i ⟨v, e⟩
  rcases bit_cases (v y) with hz | ho
  · exact Or.inr (off_mem L e hz)
  · exact Or.inl (on_mem L e ho)

private theorem slice_span (y : Y) : wordSpan (slice L y) ≤ front L y := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i, hi, rfl⟩
  exact hi

variable [FiniteDimensional F Y]

set_option maxHeartbeats 500000 in
private theorem rank_split (y : Y) :
    finrank F (front L y) + finrank F (back L y) ≤ finrank F L :=
  restricted_rank L (contract y)

/-- The homogeneous span of the projected list costs at most the coefficient rank.
At each step a nonempty image takes positive rank, so recursion on the kernel ends. -/
theorem wordSpan_le : finrank F (wordSpan (indices L)) ≤ finrank F L := by
  suffices aux : ∀ n : ℕ, ∀ P : Submodule F (Module.Dual F (Address I Y)),
      finrank F P < n → finrank F (wordSpan (indices P)) ≤ finrank F P from
    aux _ L (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intro P hp; omega
  | succ n ih =>
    intro P hp
    by_cases hn : (indices P).Nonempty
    · obtain ⟨i, v, e⟩ := hn
      have hy : ∃ y, v y = 1 := by
        by_contra h
        apply e.2.1
        exact LinearMap.ext fun y => (bit_cases (v y)).resolve_right (fun h₁ => h ⟨y, h₁⟩)
      obtain ⟨y, hy⟩ := hy
      have hne : (slice P y).Nonempty := ⟨i, on_mem P e hy⟩
      have hpos := (affine_drop hne).trans (Submodule.finrank_mono (slice_span P y))
      have hs := rank_split P y
      have hi := ih (back P y) (by omega)
      have hle : wordSpan (indices P) ≤ front P y ⊔ wordSpan (indices (back P y)) := by
        apply Submodule.span_le.mpr
        rintro _ ⟨j, hj, rfl⟩
        rcases cover P y hj with hon | hoff
        · exact Submodule.mem_sup_left hon
        · exact Submodule.mem_sup_right (word_mem hoff)
      exact (Submodule.finrank_mono hle).trans
        ((Submodule.finrank_add_le_finrank_add_finrank _ _).trans
          ((Nat.add_le_add_left hi _).trans hs))
    · rw [Set.not_nonempty_iff_eq_empty.mp hn, wordSpan, Set.image_empty,
        Submodule.span_empty, finrank_bot]
      exact Nat.zero_le _

/-- The true projected affine dimension, for a nonempty list. -/
theorem affine_bound (hn : (indices L).Nonempty) :
    1 + finrank F (vectorSpan F (indices L)) ≤ finrank F L :=
  (affine_drop hn).trans (wordSpan_le L)

theorem list_bound : (indices L).ncard ≤ 2 ^ (finrank F L - 1) :=
  ncard_le_of_wordSpan (wordSpan_le L)

omit [FiniteDimensional F Y] in
private theorem separate (hm : Mixed L) :
    ∃ y, (slice L y).Nonempty ∧ (indices (back L y)).Nonempty := by
  obtain ⟨i, j, v, u, e, e', hne⟩ := hm
  have hd : ∃ y, v y ≠ u y := by
    by_contra h
    exact hne (LinearMap.ext fun y => Classical.byContradiction fun hne' => h ⟨y, hne'⟩)
  obtain ⟨y, hy⟩ := hd
  refine ⟨y, ?_⟩
  rcases bit_cases (v y) with hv | hv <;> rcases bit_cases (u y) with hu | hu
  · exact (hy (hv.trans hu.symm)).elim
  · exact ⟨⟨j, on_mem L e' hu⟩, ⟨i, off_mem L e hv⟩⟩
  · exact ⟨⟨i, on_mem L e hv⟩, ⟨j, off_mem L e' hu⟩⟩
  · exact (hy (hv.trans hu.symm)).elim

private theorem two_powers (p q : ℕ) : 2 ^ p + 2 ^ q ≤ (2 : ℕ) ^ (p + q) + 1 := by
  have hp : 0 < (2 : ℕ) ^ p := Nat.pow_pos (by decide)
  have hq : 0 < (2 : ℕ) ^ q := Nat.pow_pos (by decide)
  obtain ⟨x, hx⟩ : ∃ x, (2 : ℕ) ^ p = x + 1 := ⟨2 ^ p - 1, by omega⟩
  obtain ⟨y, hy⟩ : ∃ y, (2 : ℕ) ^ q = y + 1 := ⟨2 ^ q - 1, by omega⟩
  rw [pow_add, hx, hy, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
  omega

/-- The sharp mixed-direction inequality. Neither disjointness of the lists
nor a direction determined by the index is assumed. -/
theorem mixed_bound (hm : Mixed L) :
    2 ≤ finrank F L ∧ (indices L).ncard ≤ 2 ^ (finrank F L - 2) + 1 := by
  obtain ⟨y, hon, hoff⟩ := separate L hm
  have hp := (affine_drop hon).trans (Submodule.finrank_mono (slice_span L y))
  have hq := affine_bound (back L y) hoff
  have hs := rank_split L y
  refine ⟨by omega, ?_⟩
  calc
    (indices L).ncard ≤ (slice L y ∪ indices (back L y)).ncard := by
      have : Finite I := Module.finite_of_finite F
      exact Set.ncard_le_ncard (cover L y)
    _ ≤ (slice L y).ncard + (indices (back L y)).ncard := Set.ncard_union_le _ _
    _ ≤ 2 ^ (finrank F (front L y) - 1) + 2 ^ (finrank F (back L y) - 1) :=
      Nat.add_le_add (ncard_le_of_wordSpan (Submodule.finrank_mono (slice_span L y)))
        (list_bound (back L y))
    _ ≤ 2 ^ ((finrank F (front L y) - 1) + (finrank F (back L y) - 1)) + 1 :=
      two_powers _ _
    _ ≤ 2 ^ (finrank F L - 2) + 1 :=
      Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) (by omega)) _

/-- At rank at least three, equality in the ordinary bound forces rigidity. -/
theorem rigidity (hr : 3 ≤ finrank F L) (he : (indices L).ncard = 2 ^ (finrank F L - 1))
    {i j : I} {v u : Module.Dual F Y} (e : Edge L i v) (e' : Edge L j u) : v = u := by
  by_contra hne
  have hm := (mixed_bound L ⟨i, j, v, u, e, e', hne⟩).2
  have hp : 2 ^ 1 ≤ (2 : ℕ) ^ (finrank F L - 2) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [show finrank F L - 1 = finrank F L - 2 + 1 by omega, pow_succ] at he
  omega

/-- One budget for one report; `h` need only bound the number of values attained. -/
theorem report_bounds {H : Type*} (C : Address I Y → H) {h : ℕ}
    (hc : (Set.range C).ncard ≤ h) :
    2 ^ finrank F (readable C) ≤ h ∧
    ((indices (readable C)).Nonempty →
      1 + finrank F (vectorSpan F (indices (readable C))) ≤ finrank F (readable C)) ∧
    (indices (readable C)).ncard ≤ 2 ^ (finrank F (readable C) - 1) ∧
    2 ^ (finrank F (readable C) - 1) ≤ (2 : ℕ) ^ (Nat.log 2 h - 1) ∧
    (Mixed (readable C) → 2 ≤ finrank F (readable C) ∧
      (indices (readable C)).ncard ≤ 2 ^ (finrank F (readable C) - 2) + 1) := by
  have hr := (pow_rank_le_reports C).trans hc
  have hl := Nat.le_log_of_pow_le (by decide : 1 < 2) hr
  exact ⟨hr, affine_bound _, list_bound _, Nat.pow_le_pow_right (by decide) (by omega),
    mixed_bound _⟩

end Graph

end PNP.MixedDirections
