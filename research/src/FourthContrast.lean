import FourthGrid

/-! The competing quantifiers. No finite adaptive sample rule can locate the zero of every admissible field. In contrast, one fixed explicit ambient function already minimizes the number of zeros for every board. Its centre is known; membership of that centre in the actual domain carries the decision. -/
namespace KnotRoundTrip.Next.Fourth
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Shore
open scoped Classical
noncomputable section
variable {n m i j k : ℕ} {φ ψ : CNF} {a b u v : TotalAssignment} {x y z w : W}

namespace Collision
open Apex (Point)
open unitInterval
open scoped ContinuousMap ComplexConjugate
variable {S : Set Point} {r : ℤ} {b s : Bool} {ε δ : ℝ}

def zeros (S : Set Point) (f : C(↥S,ℂ)) := {p : ↥S // f p=0}
def fewest (S : Set Point) (r : ℤ) (f : C(↥S,ℂ)) :=
  boundary _ r f ∧ ∀ g : C(↥S,ℂ), boundary _ r g → Nonempty (zeros _ f ↪ zeros _ g)
theorem minimizer (k : r≠0) (x : W) :
    fewest (surface (middle x) true) r (witness _ r) := by
  let T := surface (middle x) true
  let f := witness T r
  refine ⟨exact_boundary _ _ _,fun g h => ?_⟩
  have e (p : zeros T f) : p.val.val=centre := (single x k p.val).mp p.2
  have d (u v : zeros T f) : u=v := Subtype.ext (Subtype.ext ((e u).trans (e v).symm))
  have choose (u : zeros T f) : ∃ v, g v=0 := by
    have c : centre∈T := (e u) ▸ u.val.2
    exact (minimal x k).1.mp ((represented x).mp c) g h
  let F : zeros T f → zeros T g := fun t => ⟨_,Classical.choose_spec (choose t)⟩
  exact ⟨⟨F,fun u v _ => d u v⟩⟩
theorem one_formula (k : r≠0) :
    ∃ G : C(Point,ℂ), ∀ x : W,
      fewest (surface (middle x) true) r (G.comp ⟨Subtype.val,continuous_subtype_val⟩) ∧
      (∀ p : Zone x, G p.val=0 ↔ p.val=centre) ∧
      (centre∈surface (middle x) true ↔ x∈SAT.language) :=
  ⟨⟨model r,model_c r⟩,fun x => ⟨minimizer k x,single x k,represented x⟩⟩

theorem compare (k : r≠0) (t : x∈SAT.language) :
    (∀ m n : ℕ, good (grid t (2^m)) r n ↔ 2^m≤n+1) ∧
    (∀ T : Survey (Zone x), ∃ f : C(Zone x,ℂ), boundary _ r f ∧
      (∃! p, f p=0) ∧ f (Survey.output f T)≠0 ∧ ∀ p∈Survey.transcript f T, f p≠0) ∧
    fewest (surface (middle x) true) r (witness _ r) ∧
    ∃ T : Survey (Zone x), Survey.queries (witness _ r) T=0 ∧
      witness _ r (Survey.output (witness _ r) T)=0 := by
  let p : Zone x := ⟨centre,(represented _).mpr t⟩
  exact ⟨exponential t k,no_finite t k,minimizer k _,
    Survey.guess p,rfl,(single x k p).mpr rfl⟩

end Collision

end
end KnotRoundTrip.Next.Fourth
