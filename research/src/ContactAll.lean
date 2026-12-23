import ContactJoint
import ContactResult

/-! The actual screen protocol on all legal compressed boards. -/
namespace KnotRoundTrip.Next.Overall.Sensor
open Complexity Complexity.SAT
open BarrierRoundTrip.Stars (W)
open Cache (ahead candidates clock machine)
open scoped Classical
noncomputable section
variable {φ : CNF} {v : W}

theorem joint {k : ℕ} (M : TM k) (a : φ.Satisfiable) (l : v.length=2) :
    let x := panel false φ v
    let y := panel true φ v
    let S := Set.range compress
    y∈candidates M S x 22 ∧ y∉candidates M S x 23 ∧
    x∈candidates M S y 22 ∧ x∉candidates M S y 23 ∧
    (x∈closure ∧ y∉closure) := by
  obtain ⟨h,_,_,p,q⟩ := split φ a l
  have f (b : Bool) : panel b φ v∈Set.range compress := ⟨_,rfl⟩
  obtain ⟨r,s,u,t⟩ := Cache.crosses M (f _) (f _) h
  exact ⟨r,u,s,t,p,q⟩
end
end KnotRoundTrip.Next.Overall.Sensor
