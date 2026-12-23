import LatticeDigits

/-! A subcube is specified by a finite set of pinned digits. Split it on its most significant free digit. The smallest completion in the upper half is a valid representative for every long tape threshold test. -/
namespace KnotRoundTrip.Next.OwnerRows
open scoped Classical
noncomputable section

namespace Cube
open Complexity Complexity.TM Complexity.CircuitCode
open CoastlineQ.Own
open PNPBlueprint.FixedAlternation
variable {j m k n t i : ℕ} {M : TM j} {u v : Digits m} {x y r : Word}

structure Face (m : ℕ) where
  pins : Finset (Fin m)
  point : Digits m
def live (X : Face m) (u : Digits m) := ∀ i∈X.pins, u i=X.point i
def within (X Y : Face m) := ∀ u, live X u → live Y u
def restrict (X : Face m) (u : Digits m) (D : Finset (Fin m)) : Face m := ⟨X.pins ∪ D,u⟩
variable {X Y Z : Face m} {D : Finset (Fin m)}
theorem own (X : Face m) : live X X.point := fun _ _ => rfl
theorem fits (l : live X u) (D : Finset (Fin m)) :
    within (restrict X u D) X :=
  fun _ h i k => (h i (Finset.mem_union.mpr (.inl k))).trans (l i k)
theorem holds (h : live (restrict X u D) v) {i} (e : i∈D) :
    v i=u i := h _ (Finset.mem_union.mpr (.inr e))
theorem price (X : Face m) (u : Digits m) (D : Finset (Fin m)) :
    (restrict X u D).pins.card≤X.pins.card+D.card := Finset.card_union_le _ _
theorem join (p : within X Y) (q : within Y Z) : within X Z :=
  fun _ t => q _ (p _ t)

def variableAt (X : Face m) := Finset.univ \ X.pins
def Midpoint (X : Face m) (u : Digits m) := live X u ∧
  (∃ Y, within Y X ∧ Y.pins.card≤X.pins.card+1 ∧
    ∀ v, live Y v → value (List.ofFn v)≤value (List.ofFn u)) ∧
  (∃ Y, within Y X ∧ Y.pins.card≤X.pins.card+1 ∧
    ∀ v, live Y v → value (List.ofFn u)≤value (List.ofFn v))
theorem middle (X : Face m) : ∃ u, Midpoint X u := by
  by_cases h : (variableAt X).Nonempty
  · let i := (variableAt X).max' h
    have a : i∉X.pins := (Finset.mem_sdiff.mp (Finset.max'_mem _ h)).2
    let point (b : Bool) : Digits m :=
      fun j => if j∈X.pins then X.point j else if j=i then b else false
    let set := fun b => restrict X (point b) {i}
    have kept (b) : live X (point b) := fun j k => ite_eq_left k
    have le (b) := fits (kept b) {i}
    have p (b) : (set b).pins.card≤X.pins.card+1 := by
      simpa only [Finset.card_singleton] using price X (point b) {i}
    have atI (b) {v} (e : live (set b) v) : v i=b := by
      have u := holds e (Finset.mem_singleton_self i)
      simpa [point,a] using u
    refine ⟨point true,kept true,⟨set false,le false,p false,?_⟩,
      ⟨set true,le true,p true,?_⟩⟩
    · intro v l
      apply (above i (atI false l) (show point true i=true by simp [point,a]) ?_).le
      intro j g
      have k : j∈X.pins := by
        by_contra no
        have v : j∈variableAt X := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,no⟩
        exact (not_le.mpr g) (Finset.le_max' _ _ v)
      exact (le false _ l j k).trans (kept true j k).symm
    intro v l
    apply larger
    intro j b
    by_cases p : j∈X.pins
    · exact (le true _ l j p).trans ((kept true j p).symm.trans b)
    by_cases e : j=i
    · subst j;exact atI true l
    simp [point,p,e] at b
  have eq {v} (l : live X v) : v=X.point := by
    funext i
    exact l i (Classical.byContradiction fun p =>
      h ⟨i,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,p⟩⟩)
  exact ⟨X.point,own _,⟨X,fun _ t => t,Nat.le_succ _,fun v p => by rw [eq p]⟩,
    ⟨X,fun _ t => t,Nat.le_succ _,fun v p => by rw [eq p]⟩⟩

end Cube

end
end KnotRoundTrip.Next.OwnerRows
