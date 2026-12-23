import VLSingleAccess

/-!
Unused operation entries can be chosen independently. A successful
machine with M states, after enlarging the alphabet to m states, has
at least m^(m²-M²) extensions. The seed is frozen. No symmetry quotient
is taken in this enumeration, so every free entry really counts.
-/
namespace VerifierLift.Single
noncomputable section
open scoped Classical
open PNP.TriangleSimulation LivePairs
open Inventory (domain)
variable {M m d L : ℕ}

abbrev CellIndex (m : ℕ) := Fin m × Fin m
def embed (h : M≤m) (i : Fin M) : Fin m := ⟨i.val,i.isLt.trans_le h⟩

theorem inject (h : M≤m) : Function.Injective (embed h) :=
  fun _ _ e => Fin.ext (congrArg (fun a : Fin m => a.val) e)

def square (h : M≤m) (p : CellIndex M) : CellIndex m := (embed h p.1,embed h p.2)
def core (h : M≤m) := Finset.univ.image (square h)
def free (h : M≤m) := (Finset.univ : Finset (CellIndex m)) \ core h
abbrev Fill (h : M≤m) := ↥(free h) → Fin m

theorem core_size (h : M≤m) : (core h).card=M^2 := by
  have i : Function.Injective (square h) := fun _ _ e =>
    Prod.ext (inject h (congrArg Prod.fst e)) (inject h (congrArg Prod.snd e))
  rw [core,Finset.card_image_of_injective _ i,Finset.card_univ,Fintype.card_prod,
    Fintype.card_fin,pow_two]

theorem free_size (h : M≤m) : (free h).card=m^2-M^2 := by
  rw [free,Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,
    Fintype.card_prod,Fintype.card_fin,core_size,pow_two m]

theorem fill_size (h : M≤m) : Fintype.card (Fill h)=m^(m^2-M^2) := by
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,free_size]

theorem old (h : M≤m) {p : CellIndex m} (b : p∉free h) : ∃ z, square h z=p := by
  have a : p∈core h := by
    by_contra n
    exact b (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,n⟩)
  obtain ⟨z,_,e⟩ := Finset.mem_image.mp a
  exact ⟨z,e⟩

def clone (h : M≤m) (t : BinaryTable M) (f : Fill h) : Raw m :=
  (fun i j =>
     if e : (i,j)∈free h then f ⟨(i,j),e⟩
     else let z := Classical.choose (old h e)
          embed h (t.op z.1 z.2),
    fun i => embed h (t.seed i))

theorem new_entry (h : M≤m) (t : BinaryTable M) (f : Fill h) (p : ↥(free h)) :
    (clone h t f).1 p.val.1 p.val.2=f p := by
  simp only [clone,dite_eq_left p.property]

theorem clones_inj (h : M≤m) (t : BinaryTable M) : Function.Injective (clone h t) := by
  intro f g e
  funext p
  rw [← new_entry h t f p,e,new_entry]

theorem preserved (h : M≤m) (t : BinaryTable M) (f : Fill h) (i j : Fin M) :
    (clone h t f).1 (embed h i) (embed h j)=embed h (t.op i j) := by
  have fixed : (embed h i,embed h j)∉free h := by
    intro a
    exact (Finset.mem_sdiff.mp a).2 (Finset.mem_image.mpr
      ⟨(i,j),Finset.mem_univ _,rfl⟩)
  have pair : Classical.choose (old h fixed)=(i,j) := by
    have z := Classical.choose_spec (old h fixed)
    exact Prod.ext (inject h (congrArg Prod.fst z)) (inject h (congrArg Prod.snd z))
  simp only [clone,dite_eq_right fixed,pair]

theorem same_read (h : M≤m) (t : BinaryTable M) (f : Fill h)
    (d : ℕ) (x : Query) :
    read (pin d (clone h t f)) x=read (Probe.mk d M t) x := by
  let w := Complexity.pair x.1 x.2
  have e := apex_map t.op (clone h t f).1 (embed h) (preserved h t f)
    (radius d w) (initial t.seed w)
  exact congrArg Fin.val e

def good (m d L : ℕ) :=
  (Finset.univ : Finset (Raw m)).filter fun p => ∀ u∈domain L, law (read (pin d p)) u

def pass (m d L : ℕ) := (good m d L).card

theorem entry {p : Raw m} : p∈good m d L ↔ ∀ u∈domain L, read (pin d p) u=bit u :=
  (Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))).trans on_box

theorem empty (m d L : ℕ) : pass m d L=0 ↔ loses m d L := by
  simp only [pass,Finset.card_eq_zero,Finset.eq_empty_iff_forall_notMem,good,Finset.mem_filter,
    Finset.mem_univ,true_and,not_forall,exists_prop,loses,bad]

theorem fraction (h : M≤m) (t : BinaryTable M)
    (p : ∀ u∈domain L, read (Probe.mk d M t) u = bit u) :
    m^(m^2-M^2)≤pass m d L ∧ Fintype.card (Raw m) ≤ pass m d L * m^(M^2+5) := by
  have sub : Finset.univ.image (clone h t)⊆good m d L := by
    intro a b
    obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp b
    exact entry.mpr (fun u r => (same_read h t f d u).trans (p _ r))
  have lo := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ (clones_inj h t),Finset.card_univ,fill_size] at lo
  refine ⟨lo,?_⟩
  have z := Nat.mul_le_mul_right (m^(M^2+5)) lo
  rw [← pow_add,← Nat.add_assoc,Nat.sub_add_cancel (Nat.pow_le_pow_left h 2),← tables] at z
  exact z

end
end VerifierLift.Single
