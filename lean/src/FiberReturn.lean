import PNP.Replay

/-!
# Returns on witness fibers and external tests

`X` consists of solvable public inputs, `Y` of legal records, and `Z` of
further completions. A section need not reproduce the starting record.
Factoring an observation through the public input is a statement about
functions, not a bound on the cost of computing the factor.
-/
namespace FiberReturn

universe u v w t

variable {X : Type u} {Y : Type v} {Z : Type w} {A : Type t}

/-- The selector takes only the public input and returns a legal lift. -/
def IsSection (π : Y → X) (S : X → Y) : Prop := ∀ x, π (S x) = x

/-- Project a record and select a representative of its fiber. -/
def returnMap (π : Y → X) (S : X → Y) : Y → Y := S ∘ π

/-- The observation cannot distinguish records with the same projection. -/
def FiberConstant (π : Y → X) (h : Y → A) : Prop :=
  ∀ y y', π y = π y' → h y = h y'

variable {π : Y → X} {S : X → Y}

theorem section_eq (hS : IsSection π S) : π ∘ S = id :=
  funext fun x => hS x

theorem return_idempotent (hS : IsSection π S) :
    returnMap π S ∘ returnMap π S = returnMap π S :=
  funext fun y => congrArg S (hS (π y))

theorem fiber_of_factor {h : Y → A} {g : X → A} (hg : h = g ∘ π) :
    FiberConstant π h := by
  intro y y' e
  rw [hg]
  exact congrArg g e

/-- Invariance under just one fixed legal return already suffices. -/
theorem fiber_iff_return (hS : IsSection π S) (h : Y → A) :
    FiberConstant π h ↔ h = h ∘ returnMap π S := by
  constructor
  · intro hc
    funext y
    exact hc y (S (π y)) (hS (π y)).symm
  · intro he
    exact fiber_of_factor (π := π) (g := h ∘ S) he

/-- A section supplies the factor `h ∘ S` and proves its uniqueness. -/
theorem fiber_iff_factor (hS : IsSection π S) (h : Y → A) :
    FiberConstant π h ↔ ∃! g : X → A, h = g ∘ π := by
  constructor
  · intro hc
    refine ⟨h ∘ S, (fiber_iff_return hS h).mp hc, ?_⟩
    intro g hg
    funext x
    exact (congrArg g (hS x)).symm.trans (congrFun hg (S x)).symm
  · rintro ⟨g, hg, _⟩
    exact fiber_of_factor hg

/-- The section witnessing invariance can be different from the given one. -/
theorem fiber_iff_some_return (hS : IsSection π S) (h : Y → A) :
    FiberConstant π h ↔ ∃ s : X → Y, IsSection π s ∧ h = h ∘ returnMap π s := by
  constructor
  · exact fun hc => ⟨S, hS, (fiber_iff_return hS h).mp hc⟩
  · rintro ⟨s, hs, he⟩
    exact (fiber_iff_return hs h).mpr he

/-- The given section rules out a vacuous universal quantifier. -/
theorem fiber_iff_every_return (hS : IsSection π S) (h : Y → A) :
    FiberConstant π h ↔ ∀ s : X → Y, IsSection π s → h = h ∘ returnMap π s :=
  ⟨fun hc _ hs => (fiber_iff_return hs h).mp hc,
   fun hall => (fiber_iff_return hS h).mpr (hall S hS)⟩

variable {ρ : Z → Y} {T : Y → Z} {U : X → Z}

/-- The two selectors may be chosen independently. -/
theorem section_comp (hS : IsSection π S) (hT : IsSection ρ T) :
    IsSection (π ∘ ρ) (T ∘ S) :=
  fun x => (congrArg π (hT (S x))).trans (hS x)

/-- An observation on complete records must descend through the whole projection. -/
theorem record_return_iff (hS : IsSection π S) (hT : IsSection ρ T) (h : Z → A) :
    FiberConstant (π ∘ ρ) h ↔ h = h ∘ returnMap (π ∘ ρ) (T ∘ S) :=
  fiber_iff_return (section_comp hS hT) h

/-- A lift of the composite need not project to any prescribed first lift. -/
theorem composite_return_iff (hU : IsSection (π ∘ ρ) U) (h : Y → A) :
    FiberConstant π h ↔ ∀ y, h (ρ (U (π y))) = h y := by
  have hs : IsSection π (ρ ∘ U) := fun x => hU x
  rw [fiber_iff_return hs h]
  exact ⟨fun he y => (congrFun he y).symm, fun he => funext fun y => (he y).symm⟩

/-- Independent first and composite selections agree on fiber observations. -/
theorem composite_agreement (hS : IsSection π S) (hU : IsSection (π ∘ ρ) U)
    {h : Y → A} (hc : FiberConstant π h) (x : X) : h (ρ (U x)) = h (S x) :=
  hc (ρ (U x)) (S x) ((hU x).trans (hS x).symm)

/-- The second step may change the intermediate record, provided it preserves
its public projection. It receives the first return, not the original record. -/
theorem weak_two_return_iff (hS : IsSection π S) (hT : ∀ y, π (ρ (T y)) = π y)
    (h : Y → A) : FiberConstant π h ↔ ∀ y, h (ρ (T (S (π y)))) = h y :=
  composite_return_iff (π := π) (ρ := ρ) (U := T ∘ S)
    (fun x => (hT (S x)).trans (hS x)) h

/-- Exact criterion for preserving an observation through both returns. -/
theorem two_return_iff (hS : IsSection π S) (hT : IsSection ρ T) (h : Y → A) :
    FiberConstant π h ↔ ∀ y, h (ρ (T (S (π y)))) = h y :=
  composite_return_iff (π := π) (ρ := ρ) (section_comp hS hT) h

section Tests

variable {n : ℕ} {R : Type*} [Semiring R]

/-- The address is an argument of the observation, not of the selector. -/
def dot (a z : Fin n → R) : R := ∑ i, a i * z i

def unitAddress (i : Fin n) : Fin n → R := fun j => if j = i then 1 else 0

theorem dot_unit (i : Fin n) (z : Fin n → R) : dot (unitAddress i) z = z i := by
  unfold dot unitAddress
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [hji]
  · simp

/-- A single unit address reads each coordinate; no sum over addresses is needed. -/
theorem all_dot_iff (z z' : Fin n → R) :
    (∀ a, dot a z = dot a z') ↔ z = z' := by
  constructor
  · intro he
    funext i
    simpa only [dot_unit] using he (unitAddress i)
  · intro e a
    exact congrArg (dot a) e

end Tests

/-- Binary tests are chosen after both selectors have returned. Agreement at
all addresses tests exactly the chosen readout, not necessarily the record. -/
theorem binary_two_return_iff {n : ℕ} (hS : IsSection π S) (hT : IsSection ρ T)
    (h : Y → Fin n → ZMod 2) :
    FiberConstant π h ↔ ∀ y a, dot a (h (ρ (T (S (π y))))) = dot a (h y) := by
  rw [two_return_iff hS hT h]
  exact forall_congr' fun y => (all_dot_iff (h (ρ (T (S (π y))))) (h y)).symm

end FiberReturn
