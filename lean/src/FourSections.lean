import OpenRail

/-! # Four global histories saturate every star, even after one persistent
identification has been prescribed independently at each positive radius. -/
namespace FourSections
open OpenRail TwistSeal

private def basic (a b : Bool) (s : Seed) :=
  if a then s.2 else if b then s.1 else (s.1 ^^ s.2)

private theorem solve (a b c d x y : Bool) (diff : a ≠ c ∨ (a=false ∧ c=false ∧ b ≠ d)) :
    ∃! s, basic a b s = x ∧ basic c d s = y := by
  -- Choose by the three possible pairs of independent linear forms.
  have h : ∀ a b c d x y : Bool, (a ≠ c ∨ (a=false ∧ c=false ∧ b ≠ d)) →
      ∃ s : Seed, (basic a b s = x ∧ basic c d s = y) ∧
      ∀ t : Seed, (basic a b t = x ∧ basic c d t = y) → t=s := by decide
  exact h a b c d x y diff

def even (i : ℤ) := decide ((if i < 0 then (-i-1).toNat else i.toNat)%2=0)

def offset (q : Mask) (i : ℤ) (a : Bool) :=
  (if 0 < i then q i.toNat else false) ^^ (decide (0 ≤ i) && a)

theorem affine (q : Mask) (s : Seed) (i : ℤ) (a : Bool) :
    edge q s i a = (basic (decide (i=0)) (even i) s ^^ offset q i a) := by
  rcases lt_trichotomy i 0 with e|e|e
  · simp [edge,stripe,basic,offset,even,pattern,e,e.ne,not_lt_of_ge e.le]
  · subst i;simp [edge,stripe,basic,offset]
  · simp [edge,stripe,basic,offset,even,pattern,e,ne_of_gt e,not_lt_of_ge e.le]

theorem two (q : Mask) (i : ℤ) (a x y : Bool) :
    ∃! s, edge q s (i-1) a = x ∧ edge q s i a = y := by
  have diff : decide (i-1=0) ≠ decide (i=0) ∨
      (decide (i-1=0)=false ∧ decide (i=0)=false ∧ even (i-1) ≠ even i) := by
    unfold even
    split <;> split <;> simp only [ne_eq,decide_eq_decide,decide_eq_false_iff_not] <;> omega
  have elim : ∀ x y z : Bool, (x ^^ z) = y ↔ x = (y ^^ z) := by decide
  simp_rw [affine,elim]
  exact solve _ _ _ _ _ _ diff

/-- One outcome on every legal triple, and none on a forbidden triple. -/
theorem exact (q : Mask) (i : ℤ) (a : Bool) (t : Star) :
    pass i a t ↔ ∃! s : Seed, star q s i a = t := by
  constructor
  · intro h
    obtain ⟨s,⟨l,r⟩,unique⟩ := two q i a t.1 t.2.2
    have m : rung q s i = t.2.1 := by
      have check := global q s i a
      unfold law at check
      rw [l,r] at check
      exact (by decide : ∀ x y z d : Bool, (x ^^ y) = d → (x ^^ z) = d → y=z)
        _ _ _ _ check h
    exact ⟨s,Prod.ext l (Prod.ext m r),fun z e => unique z
      ⟨congrArg Prod.fst e,congrArg (fun p : Star => p.2.2) e⟩⟩
  · rintro ⟨s,e,_⟩
    exact e ▸ local_pass q s i a

/-- This is an exact uniform model at all stars, not just separate
existence of possibly different families of completions for each site. -/
theorem all_escape (q : Mask) :
    (∀ s i a, law (edge q s) (rung q s) i a) ∧
    (∀ s (n : ℕ), 0<n → edge q s n (q n) = edge q s (-(n:ℤ)-1) (!(q n))) ∧
    ∀ i a t, pass i a t ↔ ∃! s, star q s i a = t :=
  ⟨global q,fun s n h => (one_closure q s n h _).mpr rfl,exact q⟩
end FourSections
