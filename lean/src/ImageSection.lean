import BackRule
import CompleteWord
import RestrictImage

/-!
# The actual image of the original prefix solver

Fix a formula and one depth. The witness, not a tagged copy of its input,
is the returned value. In particular no test address is a selector input.
-/
namespace SolverImage
open PNP.PrefixLanguage (Word Live)
open PNP.Transfer (Reader Correct)
open Complexity.SAT.ThreeSAT (Witness witness_length_le)
open FiberReturn

abbrev Domain (x : Word) (d : ℕ) := {p : Word // p.length = d ∧ Live x p}
abbrev Bundle (x : Word) (d : ℕ) := {w : Word // Witness x w ∧ d ≤ w.length}

def project {x : Word} {d : ℕ} (w : Bundle x d) : Domain x d :=
  ⟨w.val.take d,by simp [List.length_take,w.property.2],w.val,w.property.1,List.take_prefix _ _⟩

def sectionOf {r : Reader} (hr : Correct r) (x : Word) (d : ℕ) : Domain x d → Bundle x d :=
  fun p => ⟨pick r x p.val,pick_ok hr p.property.2,
    p.property.1.ge.trans (extends_pick r x p.val).length_le⟩

theorem undo {r : Reader} (hr : Correct r) (x : Word) (d : ℕ) :
    IsSection project (sectionOf hr x d) := by
  intro p
  apply Subtype.ext
  change (pick r x p.val).take d = p.val
  have e := List.prefix_iff_eq_take.mp (extends_pick r x p.val)
  rw [p.property.1] at e
  exact e.symm

/-- No formula, prefix, challenge or tag is appended to the bare witness. -/
theorem bare_injection {r : Reader} (hr : Correct r) (x : Word) (d : ℕ) :
    Function.Injective (fun p : Domain x d => pick r x p.val) := by
  intro p q same
  have eq : sectionOf hr x d p = sectionOf hr x d q := Subtype.ext same
  exact ((undo hr x d p).symm.trans (congrArg project eq)).trans (undo hr x d q)

def image (x : Word) (d : ℕ) : Set Word := {w | ∃ p, p.length = d ∧ Back x w p}

theorem actual_image {r : Reader} (hr : Correct r) (x : Word) (d : ℕ) :
    image x d = Set.range (fun p : Domain x d => pick r x p.val) := by
  ext w
  constructor
  · rintro ⟨p,hp,back⟩
    obtain ⟨live,out⟩ := (back_iff hr x w p).mp back
    exact ⟨⟨p,hp,live⟩,out⟩
  · rintro ⟨p,rfl⟩
    exact ⟨p.val,p.property.1,(back_iff hr _ _ _).mpr ⟨p.property.2,rfl⟩⟩

/-- Membership is a fixed-point test, not the mere existence of a legal lift. -/
theorem image_fixed {r : Reader} (hr : Correct r) (x : Word) (d : ℕ) (w : Word) :
    w ∈ image x d ↔ Witness x w ∧ d ≤ w.length ∧ pick r x (w.take d) = w := by
  rw [actual_image hr x d]
  constructor
  · rintro ⟨p,rfl⟩
    have e : (pick r x p.val).take d = p.val := congrArg Subtype.val (undo hr x d p)
    exact ⟨(sectionOf hr x d p).property.1,(sectionOf hr x d p).property.2,by rw [e]⟩
  · rintro ⟨hw,le,he⟩
    exact ⟨project (x:=x) (d:=d) ⟨w,hw,le⟩,he⟩

/-- Every selected observation can be pulled back along the *actual* image.
No constancy on all legal witnesses of a prefix is necessary here. -/
theorem pullback {r : Reader} (hr : Correct r) (x : Word) (d : ℕ) {A : Type*}
    (h : Word → A) (g : Word → A) :
    (∀ p : Domain x d, h (pick r x p.val) = g p.val) ↔
      ∀ w ∈ image x d, h w = g (w.take d) := by
  rw [actual_image hr x d]
  have e (p : Domain x d) : (pick r x p.val).take d = p.val :=
    congrArg Subtype.val (undo hr x d p)
  constructor
  · rintro hq _ ⟨p,rfl⟩; rw [e];exact hq p
  · intro hq p
    exact (hq _ ⟨p,rfl⟩).trans (congrArg g (e p))

/-- The assumption fixes one solver before all formulas and depths. -/
theorem uniform (he : Complexity.P = Complexity.NP) :
    ∃ r : Reader, Correct r ∧ ∀ x d,
      Function.Injective (fun p : Domain x d => pick r x p.val) ∧
      ∀ w : Word, w ∈ image x d ↔ Witness x w ∧ d ≤ w.length ∧ pick r x (w.take d) = w := by
  obtain ⟨r,hr⟩ := GateSelf.Site.reader_of_collapse he
  exact ⟨r,hr,fun x d => ⟨bare_injection hr x d,image_fixed hr x d⟩⟩
end SolverImage
