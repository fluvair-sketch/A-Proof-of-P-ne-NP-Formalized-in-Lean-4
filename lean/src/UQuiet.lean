import UResidue
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.IntervalCases

/-! If the number of data strands is a positive multiple of 10, the
entire commuting background contributes 1 modulo 11. We do not need
the exact clique polynomial or an enumeration of large colourings. -/
namespace KnotRoundTrip.Next.Universal.Small
open Frame (joins)
open Palette (Edge edge indexing label)
open Finset
open scoped Classical
noncomputable section

def clique (s : Finset Edge) := ∀ a∈s, ∀ b∈s, joins a.val b.val
def neighbors (i : C) := (List.finRange 15).filter fun j => decide (mul i j=j)
theorem seven : ∀ i, (neighbors i).length=7 := by decide +kernel

theorem narrow {s : Finset Edge} (h : clique s) : s.card≤7 := by
  by_cases z : s=∅
  · simp [z]
  obtain ⟨u,hu⟩ := nonempty_iff_ne_empty.mpr z
  obtain ⟨i,rfl⟩ := indexing.surjective u
  have sub : s⊆(neighbors i).toFinset.image edge := by
    intro v hv
    obtain ⟨j,rfl⟩ := indexing.surjective v
    have e : mul i j=j := indexing.injective ((exact i j).symm.trans
      (Subtype.ext ((Frame.fix _ _).mpr (h _ hu _ hv))))
    exact mem_image.mpr ⟨j,by simp [neighbors,e],rfl⟩
  have n : (neighbors i).Nodup := (List.nodup_finRange 15).filter _
  exact (card_le_card sub).trans (card_image_le.trans
    (le_of_eq ((List.toFinset_card_of_nodup n).trans (seven _))))

def allow (s : Finset Edge) :=
  s.image (fun a => Sum.inl a : Edge → Shade) ∪
  univ.image (fun b => Sum.inr b : Passive → Shade)

theorem allowance (s : Finset Edge) : (allow s).card=s.card+23 := by
  unfold allow
  rw [card_union_of_disjoint,card_image_of_injective _ Sum.inl_injective,
    card_image_of_injective _ Sum.inr_injective,card_univ,cardP]
  rw [disjoint_left]
  intro a h v
  obtain ⟨b,_,rfl⟩ := mem_image.mp h
  obtain ⟨c,_,e⟩ := mem_image.mp v
  cases e

variable {J : Type} [Fintype J]

def used (u : J → Shade) := univ.filter fun a => ∃ j, u j=.inl a
def within (J : Type) [Fintype J] (s : Finset Edge) :=
  univ.filter fun u : J → Shade => used u⊆s

theorem all (u : J → Shade) (s : Finset Edge) :
    used u⊆s ↔ ∀ j, u j∈allow s := by
  constructor
  · intro h j
    cases e : u j with
    | inl a =>
      exact mem_union_left _ (mem_image_of_mem _ (h (mem_filter.mpr ⟨mem_univ _,j,e⟩)))
    | inr b => exact mem_union_right _ (mem_image_of_mem _ (mem_univ _))
  · intro h a ha
    obtain ⟨_,j,e⟩ := mem_filter.mp ha
    have hit := h j
    rw [e] at hit
    simpa [allow] using hit

theorem number (J : Type) [Fintype J] (s : Finset Edge) :
    (within J s).card=(s.card+23)^Fintype.card J := by
  let g : (J → ↥(allow s)) → (J → Shade) := fun v j => v j
  have inject : Function.Injective g := fun _ _ h => funext fun j =>
    Subtype.ext (congrFun h j)
  have e : within J s=univ.image g := by
    ext u
    rw [within,mem_filter,mem_image]
    simp only [mem_univ,true_and,all]
    exact ⟨fun h => ⟨(fun j => ⟨u j,h j⟩),rfl⟩,by
      rintro ⟨v,rfl⟩
      exact fun j => (v j).property⟩
  rw [e,card_image_of_injective _ inject,card_univ,Fintype.card_fun,Fintype.card_coe,allowance]

def coeff (J : Type) [Fintype J] (t : Finset Edge) : F :=
  ((univ.filter (fun u : J → Shade => used u=t)).card : F)

theorem partition (J : Type) [Fintype J] (s : Finset (J → Shade)) (T : Finset (Finset Edge))
    (act : ∀ u : J → Shade, u∈s ↔ used u∈T) :
    (s.card:F)=∑ t ∈ T, coeff J t := by
  have eq : s.card=∑ t ∈ T, (s.filter (fun u => used u=t)).card :=
    card_eq_sum_card_fiberwise fun i h => (act i).mp h
  rw [eq,Nat.cast_sum]
  apply sum_congr rfl
  intro t ht
  have e : s.filter (fun u => used u=t)=(univ.filter fun u : J → Shade => used u=t) := by
    ext u
    simp only [mem_filter,mem_univ,true_and,act]
    exact ⟨And.right,fun v => ⟨v.symm ▸ ht,v⟩⟩
  rw [e]
  rfl

theorem uniform (J : Type) [Fintype J] (rounds : 10∣Fintype.card J)
    (s : Finset Edge) (small : s.card≤7) :
    (∑ t∈s.powerset, coeff J t)=1 := by
  rw [←partition J (within J s) s.powerset (by intro u;simp [within])]
  obtain ⟨k,hk⟩ := rounds
  rw [number,hk,Nat.cast_pow,pow_mul]
  have val : ∀ n : ℕ, n≤7 → (((n+23:ℕ):F)^10=1) := by
    intro n low;interval_cases n <;> decide +kernel
  rw [val _ small,one_pow]

theorem vanishes (J : Type) [Fintype J] (rounds : 10∣Fintype.card J)
    (s : Finset Edge) (small : s.card≤7) :
    coeff J s=if s=∅ then 1 else 0 := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    have e := uniform J rounds s small
    by_cases z : s=∅
    · subst s;simpa using e
    rw [ite_eq_right z]
    have a : (∑ t ∈ s.powerset.erase s, coeff J t)=1 := by
      have m : (∅ : Finset Edge)∈s.powerset.erase s :=
        mem_erase.mpr ⟨Ne.symm z,mem_powerset.mpr (empty_subset _)⟩
      rw [sum_eq_single_of_mem ∅ m]
      · rw [ih ∅ (by simpa using nonempty_iff_ne_empty.mpr z) (by simp),ite_eq_left rfl]
      intro t ht nt
      obtain ⟨ne,v⟩ := mem_erase.mp ht
      have q := mem_powerset.mp v
      rw [ih t (Finset.ssubset_iff_subset_ne.mpr ⟨q,ne⟩) ((card_le_card q).trans small),ite_eq_right nt]
    rw [← add_sum_erase _ _ (mem_powerset.mpr (Subset.refl s)),a] at e
    exact add_right_cancel (e.trans (zero_add _).symm)

theorem quiet_iff {I : Type} [Fintype I] (x : Tuple I) : Quiet x ↔ clique (used x) := by
  constructor
  · intro h a ha b hb
    obtain ⟨_,i,hi⟩ := mem_filter.mp ha
    obtain ⟨_,j,hj⟩ := mem_filter.mp hb
    have u := h i j
    rwa [data,data,hi,hj] at u
  intro h i j
  simp only [data]
  cases a : x i with
  | inr => simp [flux,joins]
  | inl u =>
    cases b : x j with
    | inr => simp [flux,joins]
    | inl v => exact h u (mem_filter.mpr ⟨mem_univ _,i,a⟩) v (mem_filter.mpr ⟨mem_univ _,j,b⟩)

theorem background (I : Type) [Fintype I] (rounds : 10∣Fintype.card (Name I)) :
    (((univ.filter (fun x : Tuple I => Quiet x)).card:ℕ):F)=1 := by
  rw [partition (Name I) _ (univ.filter clique) (by intro u;simp [quiet_iff])]
  have m : (∅ : Finset Edge)∈univ.filter clique := by simp [clique]
  rw [sum_eq_single_of_mem ∅ m]
  · rw [vanishes _ rounds _ (by simp),ite_eq_left rfl]
  intro t ht nt
  rw [vanishes _ rounds _ (narrow (mem_filter.mp ht).2),ite_eq_right nt]

end
end KnotRoundTrip.Next.Universal.Small
