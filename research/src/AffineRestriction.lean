import ParityCircuit

/-! Pull a full straight-line circuit, with all fanout intact, back
along an affine map. The number of charged products is unchanged. -/
namespace VerifierLift.Parity
noncomputable section
variable {U V : Type} [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]

def Aff (e : U → V) : Prop := ∀ x y, e (x+y) = e x + e y - e 0

theorem Aff.linear {e : U → V} (h : Aff e) :
    ∃ l : U →ₗ[F] V, ∀ x, e x = l x + e 0 := by
  let L : U →ₗ[F] V := {
    toFun := fun x => e x - e 0
    map_add' := by intro x y; rw [h x y]; abel
    map_smul' := by
      intro t x
      rcases (by decide : ∀ c : F, c=0 ∨ c=1) t with rfl|rfl <;> simp }
  exact ⟨L,fun x => (sub_add_cancel (e x) (e 0)).symm⟩

theorem Free.pull {G : List (Wire V)} {f : Wire V} (h : Free G f)
    {e : U → V} (he : Aff e) : Free (G.map (fun g => g ∘ e)) (f ∘ e) := by
  induction h with
  | const c => exact .const c
  | linear t =>
    obtain ⟨l,hl⟩ := he.linear
    have eq : (fun x => t x) ∘ e = fun x => t (l x) + t (e 0) := by
      funext x
      simp only [Function.comp_apply]
      rw [hl x,map_add]
    rw [eq]
    exact .plus (.linear (t.comp l)) (.const _)
  | old mem => exact .old (List.mem_map.mpr ⟨_,mem,rfl⟩)
  | plus _ _ ha hb => exact .plus ha hb

theorem Built.pull {G : List (Wire V)} {k : ℕ} (h : Built k G)
    {e : U → V} (he : Aff e) : Built k (G.map (fun g => g ∘ e)) := by
  induction h with
  | init => exact .init
  | gate _ a b ih => exact ih.gate (a.pull he) (b.pull he)

theorem Computes.pull {f : Wire V} {k : ℕ} (h : Computes k f)
    {e : U → V} (he : Aff e) : Computes k (f ∘ e) := by
  obtain ⟨s,hk,G,b,u⟩ := h
  exact ⟨s,hk,_,b.pull he,u.pull he⟩

/-- Any affine copy of OR on r bits costs r-1 products. -/
theorem cube {I : Type} [Fintype I] {k : ℕ} {e : (I → F) → V} {f : Wire V}
    (he : Aff e) (h : Computes k f) (detect : ∀ v, f (e v) = 0 ↔ v = 0) :
    Fintype.card I ≤ k+1 := by
  have low := (unrestricted (I:=I)).2
    (show k ∈ {m | Solves (Set.univ : Set (I → F)) m}
      from ⟨_,h.pull he,(detect 0).mpr rfl,fun x _ => detect x⟩)
  omega

end
end VerifierLift.Parity
