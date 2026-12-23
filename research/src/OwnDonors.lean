import OwnLineage

/-! Minimal incompatible sets of old reads. A source supplies one
symbol per physical address, including when target and head slots
alias. In a minimal conflict each missing read has its own donor. -/
namespace CoastlineQ.Own.Donors
open Complexity Complexity.TM
open KnotRoundTrip.Next.Coast.Native
open scoped Classical
noncomputable section

abbrev Slot := Fin 2 ⊕ Bool

variable {α : Type} (sources : α → Prop) (cells : α → Writable → Γ)
    (loc : Slot → Writable) (v : Slot → Γ)

def Star : Prop :=
  ∃ S : Finset Slot, 3 ≤ S.card ∧ S.card ≤ 4 ∧ Set.InjOn loc ↑S ∧
    (¬ ∃ s, sources s ∧ ∀ i ∈ S, cells s (loc i) = v i) ∧
    ∃ f : Slot → α, Set.InjOn f ↑S ∧ ∀ i ∈ S, sources (f i) ∧
      ∀ r ∈ S, (cells (f i) (loc r) = v r ↔ r ≠ i)

private theorem three
    (pairs : ∀ i j : Slot, ∃ s, sources s ∧ cells s (loc i) = v i ∧ cells s (loc j) = v j)
    (S : Finset Slot) (bad : ¬ ∃ s, sources s ∧ ∀ i ∈ S, cells s (loc i) = v i) :
    3 ≤ S.card := by
  by_contra! few
  rcases (show S.card = 0 ∨ S.card = 1 ∨ S.card = 2 by omega) with h|h|h
  · obtain ⟨s,a,_⟩ := pairs (.inr false) (.inr false)
    exact bad ⟨s,a,by simp [Finset.card_eq_zero.mp h]⟩
  · obtain ⟨i,eq⟩ := Finset.card_eq_one.mp h
    obtain ⟨s,a,b,_⟩ := pairs i i
    exact bad ⟨s,a,by simp [eq,b]⟩
  obtain ⟨i,j,_,eq⟩ := Finset.card_eq_two.mp h
  obtain ⟨s,a,b,c⟩ := pairs i j
  exact bad ⟨s,a,by simp [eq,b,c]⟩

theorem star (sound : Consistent loc v)
    (pairs : ∀ i j : Slot, ∃ s, sources s ∧ cells s (loc i) = v i ∧ cells s (loc j) = v j)
    (none : ¬ ∃ s, sources s ∧ ∀ i : Slot, cells s (loc i) = v i) :
    Star sources cells loc v := by
  let fits (S : Finset Slot) := ∃ s, sources s ∧ ∀ i ∈ S, cells s (loc i) = v i
  have blocked : ¬ fits Finset.univ := by
    rintro ⟨s,h,a⟩
    exact none ⟨s,h,fun i => a i (Finset.mem_univ _)⟩
  have witness : ∃ n : ℕ, ∃ S : Finset Slot, S.card = n ∧ ¬ fits S :=
    ⟨_,Finset.univ,rfl,blocked⟩
  obtain ⟨S,sz,bad⟩ := Nat.find_spec witness
  have each (i : Slot) (hi : i ∈ S) :
      ∃ s, sources s ∧ ∀ r ∈ S, (cells s (loc r) = v r ↔ r ≠ i) := by
    have smaller : (S.erase i).card < Nat.find witness :=
      (Finset.card_erase_lt_of_mem hi).trans_eq sz
    have ok : fits (S.erase i) := by
      by_contra fail
      exact Nat.find_min witness smaller ⟨_,rfl,fail⟩
    obtain ⟨s,a,rest⟩ := ok
    have miss : cells s (loc i) ≠ v i := by
      intro hit
      refine bad ⟨s,a,fun r hr => ?_⟩
      by_cases e : r = i
      · exact e.symm ▸ hit
      exact rest r (Finset.mem_erase.mpr ⟨e,hr⟩)
    exact ⟨s,a,fun r hr => ⟨fun hit e => miss (e ▸ hit),
      fun e => rest r (Finset.mem_erase.mpr ⟨e,hr⟩)⟩⟩
  obtain ⟨s₀,_,_⟩ := pairs (.inr false) (.inr false)
  let f : Slot → α := fun i => if h : i ∈ S then (each i h).choose else s₀
  have exact_read (i : Slot) (hi : i ∈ S) : sources (f i) ∧
      ∀ r ∈ S, (cells (f i) (loc r) = v r ↔ r ≠ i) := by
    rw [show f i = (each i hi).choose by simp [f,hi]]
    exact (each i hi).choose_spec
  refine ⟨S,three sources cells loc v pairs S bad,?_,?_,bad,f,?_,exact_read⟩
  · exact (Finset.card_le_univ S).trans_eq (by simp [Slot])
  · intro i hi j hj same
    by_contra ne
    have match_j := ((exact_read i hi).2 j hj).mpr (Ne.symm ne)
    have match_i : cells (f i) (loc i) = v i := by rw [same,match_j,sound i j same]
    exact ((exact_read i hi).2 i hi).mp match_i rfl
  intro i hi j hj same
  by_contra ne
  have match_i := ((exact_read j hj).2 i hi).mpr ne
  rw [← same] at match_i
  exact ((exact_read i hi).2 i hi).mp match_i rfl

theorem two (sound : Consistent loc v)
    (pairs : ∀ i j : Slot, ∃ s, sources s ∧ cells s (loc i) = v i ∧ cells s (loc j) = v j)
    (few : ∃ a b, ∀ s, sources s → s = a ∨ s = b) :
    ∃ s, sources s ∧ ∀ i : Slot, cells s (loc i) = v i := by
  by_contra none
  obtain ⟨S,large,_,_,_,f,inj,good⟩ := star sources cells loc v sound pairs none
  obtain ⟨a,b,cover⟩ := few
  have sub : S.image f ⊆ ({a,b} : Finset α) := by
    intro s hs
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hs
    simpa only [Finset.mem_insert,Finset.mem_singleton] using cover _ (good i hi).1
  have small := (Finset.card_le_card sub).trans (Finset.card_insert_le a {b})
  rw [Finset.card_image_of_injOn inj,Finset.card_singleton] at small
  omega

end
end CoastlineQ.Own.Donors
#print axioms CoastlineQ.Own.Donors.star
#print axioms CoastlineQ.Own.Donors.two
