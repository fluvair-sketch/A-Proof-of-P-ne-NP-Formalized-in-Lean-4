import CoastBudget
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi

/-! The actual simultaneous tests form a simplicial complex of
jointly payable row sets. A minimal obstruction induces precisely
a simplex boundary, with its own independently paid witness for
each missing facet. -/
namespace KnotRoundTrip.Next.Coast.Native
open Complexity Complexity.TM Complexity.CircuitCode
open scoped Classical
noncomputable section
variable {k t j w d B T : ℕ} {raw : TMDesc}
variable {N : ℕ} {c : Cfg 1 raw.toTM.Q} {state : ℕ → Option raw.toTM.Q}
open Finset

def words (n : ℕ) : Finset Bits := univ.image (List.ofFn : (Fin n → Bool) → Bits)
theorem words_iff (n : ℕ) (r : Bits) : r∈words n ↔ r.length=n := by
  constructor
  · intro p;obtain ⟨_,_,rfl⟩ := mem_image.mp p;exact List.length_ofFn
  intro e
  subst n;exact mem_image.mpr ⟨r.get,mem_univ _,List.ofFn_get _⟩
def within (w N : ℕ) (C : RawCircuit) := C.WellFormed (width w) ∧ C.encode.length≤N^3
def fits (raw : TMDesc) (w d N : ℕ) (c : Cfg 1 raw.toTM.Q) (state : ℕ → Option raw.toTM.Q)
    (S : Finset Bits) := ∃ C, within w N C ∧ ∀ r∈S, clears raw w d c state C r
def simultaneous (raw : TMDesc) (w d N : ℕ) (c : Cfg 1 raw.toTM.Q)
    (state : ℕ → Option raw.toTM.Q) :=
  fits raw w d N c state (words (trialBitLength 2 w))

theorem restriction {S R : Finset Bits} (h : fits raw w d N c state S) (l : R⊆S) :
    fits raw w d N c state R := by
  obtain ⟨C,p,q⟩ := h
  exact ⟨C,p,fun _ t => q _ (l t)⟩
theorem dual (S : Finset Bits) : ¬fits raw w d N c state S ↔ Blacklist raw w d N c state S := by
  simp only [fits,within,Blacklist]
  push Not
  simp only [and_imp]

structure Boundary (raw : TMDesc) (w d N : ℕ) (c : Cfg 1 raw.toTM.Q)
    (state : ℕ → Option raw.toTM.Q) (S : Finset Bits) : Prop where
  exact_width : ∀ r∈S, r.length=trialBitLength 2 w
  large : limit N<S.card
  proper : ∀ T⊆S, fits raw w d N c state T ↔ T≠S

theorem minimal (h : Negative raw w d c) (n : 1024≤N) (a : w=2*N+3)
    (e : ¬simultaneous raw w d N c state) :
    ∃ S, Boundary raw w d N c state S := by
  let R := words (trialBitLength 2 w)
  let K := R.powerset.filter fun S => ¬fits raw w d N c state S
  have k : R∈K := mem_filter.mpr ⟨mem_powerset.mpr (Finset.Subset.refl R),e⟩
  obtain ⟨S,m,l⟩ := exists_min_image K Finset.card ⟨_,k⟩
  obtain ⟨r,t⟩ := mem_filter.mp m
  have p := mem_powerset.mp r
  refine ⟨S,fun x b => (words_iff _ _).mp (p b),many h state n a ((dual S).mp t),
    fun T u => ⟨fun v q => t (q ▸ v),fun y => ?_⟩⟩
  by_contra f
  have v : T∈K := mem_filter.mpr ⟨mem_powerset.mpr (u.trans p),f⟩
  exact y (Finset.eq_of_subset_of_card_le u (l T v))

theorem facets {S : Finset Bits} (b : Boundary raw w d N c state S) :
    ∃ F : ↥S → RawCircuit, Function.Injective F ∧
    ∀ r, within w N (F r) ∧ ∀ t∈S, clears raw w d c state (F r) t ↔ t≠r.val := by
  have ex (r : ↥S) :
      ∃ C, within w N C ∧ ∀ t∈S, clears raw w d c state C t ↔ t≠r.val := by
    have ne : S.erase r.val≠S := fun t => notMem_erase r.val S (by rw [t];exact r.property)
    obtain ⟨C,p,a⟩ := (b.proper _ (erase_subset _ _)).mpr ne
    have e : ¬clears raw w d c state C r.val := by
      intro h
      have t : fits raw w d N c state S := by
        refine ⟨C,p,fun t ht => ?_⟩
        by_cases k : t=r.val
        · rwa [k]
        exact a _ (mem_erase.mpr ⟨k,ht⟩)
      exact (b.proper S (Finset.Subset.refl S)).mp t rfl
    exact ⟨C,p,fun t h => ⟨fun f q => e (q ▸ f),fun v => a t (mem_erase.mpr ⟨v,h⟩)⟩⟩
  choose F a l using ex
  refine ⟨F,fun r t p => ?_,fun r => ⟨a r,l r⟩⟩
  apply Subtype.ext
  by_contra e
  have v := (l t _ r.2).mpr e
  rw [←p] at v
  exact (l r _ r.2).mp v rfl

theorem escape (h : Negative raw w d c) (n : 1024≤N) (a : w=2*N+3)
    (R : Bits → Bits)
    (k : ∀ C, within w N C → ¬clears raw w d c state C (R C.encode))
    (S : Finset Bits) (l : S.card≤limit N) :
    ∃ C, within w N C ∧ (∀ r∈S, clears raw w d c state C r) ∧ R C.encode∉S := by
  obtain ⟨C,u,v,t⟩ := small h state n a S l
  exact ⟨C,⟨u,v⟩,t,fun f => k C ⟨u,v⟩ (t _ f)⟩
end
end KnotRoundTrip.Next.Coast.Native
