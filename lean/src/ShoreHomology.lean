import ShoreBoundary

/-! A mod-two homology class on the *induced* subcomplex of the
minimal obstructing row set. Coefficient one means membership in
a finite support. There is no claim about inclusion in a larger
complex. -/
namespace KnotRoundTrip.Next.Shore
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation.NativeSafety
open scoped Classical
noncomputable section
variable {D : TMDesc} {k t w j : ℕ}
open PNPBlueprint.FixedAlternation
open Coast (Contract Request Linked)
open CoastlineQ (Original)
variable {A : TM j} {pad : ℕ} {p : Bits} {R : Bits → Bits}

open Finset
abbrev Family := Finset (Finset Bits)
def respected (p : Bits) (S : Finset Bits) (n : ℕ) (F : Family) :=
  ∀ T∈F, T⊆S ∧ T.card=n ∧ fits p T
def modTwo (S : Finset Bits) (k : ℕ) (F : Family) : Family :=
  S.powerset.filter fun T => T.card=k ∧ (F.filter (fun U => T⊆U)).card%2=1
def H (p : Bits) (S : Finset Bits) (n : ℕ) :=
  ∃ F : Family, F.Nonempty ∧ respected p S (n+1) F ∧ modTwo S n F=∅ ∧
    ∀ G, respected p S (n+2) G → modTwo S (n+1) G≠F
def wall (S : Finset Bits) : Family := S.image S.erase

variable {S T : Finset Bits}
theorem face_size (s : S.Nonempty) : (wall S).Nonempty := by
  obtain ⟨r,v⟩ := s
  exact ⟨_,Finset.mem_image_of_mem _ v⟩
theorem separate (S : Finset Bits) : Set.InjOn S.erase (↑S : Set Bits) := by
  intro x a y b e
  by_contra h
  have q : x∈S.erase y := Finset.mem_erase.mpr ⟨h,a⟩
  rw [←e] at q;exact Finset.notMem_erase _ _ q

theorem incidence (h : T⊆S) :
    ((wall S).filter (fun U => T⊆U)).card=S.card-T.card := by
  have g : (wall S).filter (fun U => T⊆U) = (S \ T).image S.erase := by
    ext U
    constructor
    · intro u
      obtain ⟨w,k⟩ := mem_filter.mp u
      obtain ⟨r,t,rfl⟩ := mem_image.mp w
      exact mem_image.mpr ⟨r,mem_sdiff.mpr ⟨t,fun x => notMem_erase r S (k x)⟩,rfl⟩
    intro u;obtain ⟨r,t,rfl⟩ := mem_image.mp u
    obtain ⟨v,l⟩ := mem_sdiff.mp t
    exact mem_filter.mpr ⟨mem_image_of_mem _ v,fun i e =>
      mem_erase.mpr ⟨fun y => l (y ▸ e),h e⟩⟩
  rw [g,card_image_iff.mpr (fun _ a _ b => separate S (mem_sdiff.mp a).1 (mem_sdiff.mp b).1),
    card_sdiff_of_subset h]

theorem class_of_minimal (h : Obstruction p S) (l : 2≤S.card) : H p S (S.card-2) := by
  refine ⟨wall S,face_size (card_pos.mp (by omega)),?_,?_,?_⟩
  · intro T t
    obtain ⟨r,k,rfl⟩ := mem_image.mp t
    have n : S.erase r≠S := fun e => notMem_erase r S (by rw [e];exact k)
    exact ⟨erase_subset _ _,by rw [card_erase_of_mem k];omega,(h.missing _ (erase_subset _ _)).mpr n⟩
  · apply eq_empty_iff_forall_notMem.mpr
    intro T t
    obtain ⟨a,b,c⟩ := mem_filter.mp t
    rw [incidence (mem_powerset.mp a)] at c;omega
  intro G g f
  have e : G=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro T t
    obtain ⟨u,v,q⟩ := g T t
    exact (h.missing T u).mp q (Finset.eq_of_subset_of_card_le u (by omega))
  have a := face_size (show S.Nonempty from card_pos.mp (by omega))
  have z : modTwo S (S.card-2+1) G=∅ := by rw [e];simp [modTwo]
  exact a.ne_empty (f.symm.trans z)
end
end KnotRoundTrip.Next.Shore
