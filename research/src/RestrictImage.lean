import FiberReturn

/-!
# Restricting a return to the selected records

Projection recovers the input from a selected record. A test on these records
need not agree on all legal representatives of the same input.
-/

namespace RestrictImage

open FiberReturn

universe u v w a

variable {X : Type u} {Y : Type v} {Z : Type w} {A : Type a}
variable {π : Y → X} {s : X → Y}

theorem section_injective (hs : IsSection π s) : Function.Injective s := by
  intro x x' e
  exact (hs x).symm.trans ((congrArg π e).trans (hs x'))

theorem mem_range_iff_fixed (hs : IsSection π s) (y : Y) :
    y ∈ Set.range s ↔ returnMap π s y = y := by
  constructor
  · rintro ⟨x, rfl⟩
    exact congrArg s (hs x)
  · exact fun e => ⟨π y, e⟩

theorem range_eq_fixed (hs : IsSection π s) :
    Set.range s = {y | returnMap π s y = y} :=
  Set.ext (mem_range_iff_fixed hs)

/-- Projection is the inverse of selection on its actual image. -/
def imageEquiv (hs : IsSection π s) : X ≃ Set.range s where
  toFun x := ⟨s x, x, rfl⟩
  invFun y := π y.1
  left_inv := hs
  right_inv y := Subtype.ext ((mem_range_iff_fixed hs y.1).mp y.2)

@[simp] theorem imageEquiv_symm_apply (hs : IsSection π s) (y : Set.range s) :
    (imageEquiv hs).symm y = π y.1 := rfl

/-- Only values of the test on selected records enter either condition. -/
theorem on_image (hs : IsSection π s) (h : Y → A) (g : X → A) :
    (∀ x, h (s x) = g x) ↔ ∀ y ∈ Set.range s, h y = g (π y) := by
  constructor
  · rintro he _ ⟨x, rfl⟩
    exact (he x).trans (congrArg g (hs x)).symm
  · intro he x
    exact (he (s x) ⟨x, rfl⟩).trans (congrArg g (hs x))

/-- Every test factors uniquely on the image, without `FiberConstant π h` on `Y`. -/
theorem unique_factor_on_image (hs : IsSection π s) (h : Y → A) :
    ∃! g : X → A, ∀ y ∈ Set.range s, h y = g (π y) := by
  refine ⟨h ∘ s, (on_image hs h (h ∘ s)).mp (fun _ => rfl), ?_⟩
  intro g hg
  exact funext fun x => ((on_image hs h g).mpr hg x).symm

variable {ρ : Z → Y} {t : Y → Z}

/-- The second section recovers the intermediate record, so this image
formula holds even when the first map is not a section. -/
theorem range_comp (s : X → Y) (ht : IsSection ρ t) :
    Set.range (t ∘ s) = {z ∈ Set.range t | ρ z ∈ Set.range s} := by
  apply Set.ext
  intro z
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨⟨s x, rfl⟩, ⟨x, (ht (s x)).symm⟩⟩
  · rintro ⟨hz, x, hx⟩
    exact ⟨x, (congrArg t hx).trans ((mem_range_iff_fixed ht z).mp hz)⟩

/-- A two-stage test is constrained only on records passing both image checks. -/
theorem on_composite_image (hs : IsSection π s) (ht : IsSection ρ t)
    (h : Z → A) (g : X → A) :
    (∀ x, h (t (s x)) = g x) ↔
      ∀ z ∈ Set.range t, ρ z ∈ Set.range s → h z = g (π (ρ z)) := by
  have he := on_image (section_comp hs ht) h g
  rw [range_comp s ht] at he
  exact he.trans ⟨fun e z hz hy => e z ⟨hz, hy⟩, fun e z hz => e z hz.1 hz.2⟩

/-- Keep the public bit and select the record with a false second bit. -/
def selectFalse (x : Bool) : Bool × Bool := (x, false)

/-- The second bit is always false on the image, but every input also has a
true-bit representative. Recovering the input does not determine the record. -/
theorem bool_counterexample :
    IsSection Prod.fst selectFalse ∧
    (∀ y ∈ Set.range selectFalse, y.2 = false) ∧
    (∀ x : Bool, ∃ y : Bool × Bool, y.1 = x ∧ y ≠ selectFalse x) ∧
    ¬ FiberConstant (Prod.fst : Bool × Bool → Bool) Prod.snd := by
  have hs : IsSection Prod.fst selectFalse := fun _ => rfl
  refine ⟨hs, (on_image hs Prod.snd (fun _ => false)).mp (fun _ => rfl), ?_, ?_⟩
  · intro x
    refine ⟨(x, true), rfl, ?_⟩
    intro e
    have h : true = false := congrArg Prod.snd e
    cases h
  · intro hc
    have h : false = true := hc (false, false) (false, true) rfl
    cases h

end RestrictImage
