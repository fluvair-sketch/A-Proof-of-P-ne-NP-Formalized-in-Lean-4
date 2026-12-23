import PivotSupport

/-! Priority is a choice of the prover. In an inclusion-minimal
obstruction, putting ANY chosen row last is enough to force that
row for every code that has cleared its predecessors. -/
namespace KnotRoundTrip.Next.Shore.Pivot
open Complexity Complexity.TM Finset
open scoped Classical
noncomputable section
variable {p r s t c : Bits} {U V S : Finset Bits} {g : Bits → ℕ}

def postpone (S : Finset Bits) (r y : Bits) : ℕ :=
  if y=r then 1 else if y∈S then 0 else 2
theorem gaps (S : Finset Bits) (r y : Bits) :
    postpone S r y=postpone S r r ↔ y=r := by
  by_cases h : y=r
  · simp [h]
  simp [postpone,h];split <;> decide

theorem old (v : S⊆U) (r : Bits) : prior U (postpone S r) r=S.erase r := by
  ext z
  rw [prior,mem_filter,mem_erase]
  by_cases p : z=r
  · simp [p]
  by_cases k : z∈S
  · simp [k,p,postpone,v k]
  simp [k,p,postpone]
theorem now (v : S⊆U) (h : r∈S) : through U (postpone S r) r=S := by
  ext z
  rw [through,mem_filter]
  by_cases p : z=r
  · simp [p,h,v h]
  by_cases k : z∈S
  · simp [k,p,postpone,v k]
  simp [k,p,postpone]

theorem can_move (d : p∈dom) (v : S⊆U) (q : Obstruction p S) (h : r∈S) :
    (∃! s, First p U (postpone S r) s) ∧ First p U (postpone S r) r ∧
    (∃ c, contender p U (postpone S r) r c) ∧
    (∀ c, contender p U (postpone S r) r c → rawTest p c r≠[true]) ∧
    (∃ c : Bits, c.length≤p.length^3 ∧ rawTest p c r=[true]) := by
  have before : fits p (prior U (postpone S r) r) := by
    rw [old v]
    exact (q.missing _ (erase_subset _ _)).mpr
      (fun e => notMem_erase r S (by rw [e];exact h))
  have no : ¬fits p S := fun g => (q.missing _ (Finset.Subset.refl _)).mp g rfl
  have point : First p U (postpone S r) r := ⟨v h,before,by rw [now v h];exact no⟩
  have paid : p∈dom → ∃ c : Bits, c.length≤p.length^3 ∧ rawTest p c r=[true] := by
    intro d
    obtain ⟨c,b,m⟩ := Cone.singleton d r
    exact ⟨c,b,m _ (mem_singleton_self _)⟩
  refine ⟨⟨r,point,fun y x => (gaps _ _ _).mp (le_antisymm
      (earliest x point.member point.fails) (earliest point x.member x.fails))⟩,point,before,
    ?_,paid ?_⟩
  · rintro c ⟨b,u⟩ k
    rw [old v] at u
    apply no
    refine ⟨c,b,fun i t => ?_⟩
    by_cases e : i=r
    · rwa [e]
    exact u i (mem_erase.mpr ⟨e,t⟩)
  exact d

end
end KnotRoundTrip.Next.Shore.Pivot
