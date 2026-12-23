import FibrePolicy
import FibreReflect

/-! For the single literal board, the fixed policy, full K15
balance, a unique possible exceptional fibre, and an arbitrary
finite homotopy type occur together. -/
namespace KnotRoundTrip.Next.Shore.Apex.Single.Fibre
open Complexity Complexity.SAT BarrierRoundTrip
open Overall.Expand (family start)
open Overall.Cap (stamp paint continuous_paint lift_corner)
open TapeCuts (skip)
open Chambers (vertex trim)
open Chambers.Geo (Space cube corner line between draw pick round along agree)
open unitInterval
open scoped Classical ContinuousMap
noncomputable section
variable {b : Bool} {d : Slot} {a u v : TotalAssignment} {z w : Bits} {i j n : ℕ}
  {p q r : Space} {U V : Set ℕ} {φ : CNF}

variable {A B : TotalAssignment → Prop} {X : Type} [TopologicalSpace X] {F : X → Space}
open Seam (travel)

namespace Top
variable {x y w : Lit} {d e : Bool} {k : ℕ}

def represented (z : Bits) :=
  Overall.clean z ∧ Elevator.Middle.asks z ∧ emit z∈ThreeSAT.language ∧
  Overall.compress (emit z)=z ∧ readyBoard z ∧ delivered z ∧
  (∀ b s, Gate.count (Gate.occupiedBit false b z s)=20) ∧
  (∀ b, Gate.parity false b z true false false true=false) ∧
  (∀ b s, ContractibleSpace ↥(rays z b s)) ∧
  (∀ s, rays z false s=rays z true s) ∧
  (region z peak).Nonempty ∧
  (∀ d, d≠peak → (region z d).Nonempty → ContractibleSpace ↥(region z d))

theorem represent (g : last φ) : represented (message φ) := by
  obtain ⟨u,v,w,k⟩ := current φ
  have q : readyBoard (message φ) := ⟨u,by rw [exact_task (last_three g)];exact retained_last g⟩
  obtain ⟨c,r,h,x⟩ := equality q
  exact ⟨u,v,w,k,q,recorded q,c,r,h,x,(active u).mpr (criterion q),fun _ => regular⟩

def choose (φ : CNF) (a : TotalAssignment) := message (prepare a φ)
theorem solve (g : φ.Is3CNF) (h : CNF.evalTotal a φ=true) :
    represented (choose φ a) ∧
    Nonempty (↥(region (choose φ a) peak) ≃ₕ ↥(cube φ)) := by
  have k := placed_last g h
  obtain ⟨f⟩ := every (last_three k)
  exact ⟨represent k,⟨f.trans (tickets a φ)⟩⟩

open Subdivision (lock graph carrier Mesh)
def instanceOf (G : Flags.Graph) := lock G (Spot.Free.board [])
theorem flag_type (G : Flags.Graph) :
    ∃ a, CNF.evalTotal a (instanceOf G)=true ∧
    represented (choose (instanceOf G) a) ∧
    Nonempty (↥(region (choose (instanceOf G) a) peak) ≃ₕ ↥(Flags.simplex G)) := by
  obtain ⟨e⟩ := Subdivision.graph_type G []
  obtain ⟨p,t⟩ := point G
  let q := e.invFun ⟨p,t⟩
  have v : CNF.evalTotal (pick q.val) (instanceOf G)=true := (q.2.2 _ (round _)).2
  obtain ⟨h,⟨k⟩⟩ := solve (Subdivision.typed _ _) v
  exact ⟨_,v,h,⟨k.trans e⟩⟩

theorem classification {Y : Type} [TopologicalSpace Y] (u : represented z)
    (e : ↥(region z peak) ≃ₕ Y) :
    (∃! d, exceptional z d) ↔ ¬ContractibleSpace Y := by
  constructor
  · rintro ⟨d,v,_⟩ c
    obtain rfl := unique _ _ v
    exact v.2 (e.contractibleSpace_iff.mpr c)
  intro n
  have k : (region z peak).Nonempty := (active u.1).mpr (criterion u.2.2.2.2.1)
  exact ⟨peak,⟨k,fun h => n (e.contractibleSpace_iff.mp h)⟩,unique z⟩

theorem realization :
    emit∈FP ∧ ask∈FP ∧ (∀ x, Overall.compress (emit (Overall.compress x)) = Overall.compress x) ∧
    ∀ (V : Type) [Fintype V] (K : Mesh V), ∃ z, represented z ∧
      Nonempty (↥(region z peak) ≃ₕ ↥(carrier K)) ∧
      ((∃! d, exceptional z d) ↔ ¬ContractibleSpace ↥(carrier K)) := by
  refine ⟨fast,uniform,returns,fun V inst K => ?_⟩
  obtain ⟨a,_,r,⟨e⟩⟩ := flag_type (graph K)
  have h := e.trans (Subdivision.subdivide K).toHomotopyEquiv
  exact ⟨_,r,⟨h⟩,classification r h⟩

end Top

end
end KnotRoundTrip.Next.Shore.Apex.Single.Fibre
