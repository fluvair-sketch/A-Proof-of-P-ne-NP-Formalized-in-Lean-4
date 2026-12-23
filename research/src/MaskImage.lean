import MaskNet
import MaskBoard
import InverseGate

/-!
# One formula per site and two injective images

The two witness lists are not enumerated. Both maps are obtained from the
same fixed reader. Each is an injection into bare witnesses, with the mask
itself recovered by projection. Their intersection measures removability.
-/
namespace SolverImage
open GateSelf
open PNP.PrefixLanguage (Word Live)
open PNP.Transfer (Reader Correct)
variable {n k : ℕ}

def Bad (s : Site n 1 k) (a : Wire k) := ∃ v, (s.bypass a).run v 0 ≠ s.original.run v 0

def Represents (s : Site n 1 k) (x : Word) := ∀ a : Wire k,
  Live x (mask a ++ [true]) ∧ (Live x (mask a ++ [false]) ↔ Bad s a)

/-- The formula is frozen before the reader and before the replacement. -/
theorem single_formula (s : Site n 1 k) : ∃ x, Represents s x := by
  obtain ⟨C,_,hc⟩ := program s
  obtain ⟨x,hx⟩ := one_board C
  exact ⟨x,fun a => ⟨(hx a).1,(hx a).2.trans (exists_congr (hc a))⟩⟩

def selected {d : ℕ} (r : Reader) (x : Word) (a : Vec d) := pick r x (mask a)
def backup {d : ℕ} (r : Reader) (x : Word) (a : Vec d) := pick r x (mask a ++ [true])

/-- These projections are valid even before checking the reader. -/
theorem first_mask {d : ℕ} (r : Reader) (x : Word) (a : Vec d) :
    (selected r x a).take d = mask a ∧ (backup r x a).take d = mask a := by
  have proj {w : Word} (h : mask a <+: w) : w.take d = mask a := by
    have e := List.prefix_iff_eq_take.mp h
    rw [mask_length] at e
    exact e.symm
  exact ⟨proj (extends_pick r x _),
    proj ((List.prefix_append _ [true]).trans (extends_pick r x _))⟩

theorem injections (d : ℕ) (r : Reader) (x : Word) :
    Function.Injective (@selected d r x) ∧ Function.Injective (@backup d r x) := by
  constructor
  · intro a b h
    apply mask_injective
    rw [← (first_mask r x a).1,← (first_mask r x b).1,h]
  · intro a b h
    apply mask_injective
    rw [← (first_mask r x a).2,← (first_mask r x b).2,h]

variable {r : Reader} (hr : Correct r) {s : Site n 1 k} {x : Word} (rep : Represents s x)
include hr rep

theorem live_pair (a : Wire k) :
    Back x (selected r x a) (mask a) ∧ Back x (backup r x a) (mask a ++ [true]) := by
  have right := (rep a).1
  obtain ⟨w,hw,hpre⟩ := right
  have hp : Live x (mask a) := ⟨w,hw,(List.prefix_append _ [true]).trans hpre⟩
  exact ⟨(back_iff hr _ _ _).mpr ⟨hp,rfl⟩,
    (back_iff hr _ _ _).mpr ⟨⟨w,hw,hpre⟩,rfl⟩⟩

theorem retained (a : Wire k) :
    backup r x a ∈ image x (k+2) ∧ (backup r x a ∈ image x (k+1) ↔ ¬ Bad s a) := by
  have h := (live_pair hr rep a).2
  have e := survives h
  rw [mask_length,(rep a).2] at e
  exact ⟨⟨_,by simp [mask_length],h⟩,e⟩

/-- A retained backup can match only its own mask, not any other mask. -/
theorem diagonal (a b : Wire k) :
    selected r x a = backup r x b ↔ a = b ∧ ¬ Bad s a := by
  constructor
  · intro eq
    have same : a = b := by
      apply mask_injective
      rw [← (first_mask r x a).1,← (first_mask r x b).2,eq]
    subst b
    exact ⟨rfl,(retained hr rep a).2.mp (eq ▸
      (show selected r x a ∈ image x (k+1) from ⟨_,mask_length a,(live_pair hr rep a).1⟩))⟩
  · rintro ⟨rfl,good⟩
    have dead : ¬ Live x (mask a ++ [false]) := fun h => good ((rep a).2.mp h)
    exact ((back_iff hr x (backup r x a) (mask a)).mp (.one (live_pair hr rep a).2 dead)).2

/-- The site is indispensable iff the two actual images are disjoint. -/
theorem disjoint_iff :
    Disjoint (Set.range (@selected (k+1) r x)) (Set.range (@backup (k+1) r x)) ↔
    ¬ s.Replaceable (Site.verified s.original.own) := by
  rw [Set.disjoint_left]
  constructor
  · rintro no ⟨a,ha⟩
    have ok := (s.original.own_iff (s.bypass a)).mp ha
    have eq := (diagonal hr rep a a).mpr ⟨rfl,fun ⟨v,hv⟩ => hv (ok v)⟩
    exact no ⟨a,eq⟩ ⟨a,rfl⟩
  · rintro essential _ ⟨a,rfl⟩ ⟨b,he⟩
    have ok := ((diagonal hr rep a b).mp he.symm).2
    exact essential ⟨a,(s.original.own_iff (s.bypass a)).mpr
      (fun v => Classical.byContradiction fun ne => ok ⟨v,ne⟩)⟩

/-- Exponentially many masks; an original critical-row certificate has at
most k+2 rows. These rows do not have to be observed by the solver. -/
theorem short_certificate :
    Disjoint (Set.range (@selected (k+1) r x)) (Set.range (@backup (k+1) r x)) ↔
    ∃ S : Finset (Vec n), S.card ≤ k+2 ∧ s.Cert (Site.verified s.original.own) S :=
  (disjoint_iff hr rep).trans (s.certificate_iff _ s.original.own_solves)
end SolverImage
