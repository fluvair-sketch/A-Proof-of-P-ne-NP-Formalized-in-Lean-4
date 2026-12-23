import FibreCube
import RepeatProgram
import MeshPin

/-! One fixed middle-only printer, one switch and one potentially
exceptional positive fibre. The input may specify any finite
nonempty flag complex, hence any nonempty finite simplicial complex.
No solver has to trace a drawn knot or read the source again. -/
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

def message (φ : CNF) := Tandem.middle (clean φ).encode

theorem current (φ : CNF) :
    Overall.clean (message φ) ∧ Elevator.Middle.asks (message φ) ∧
    emit (message φ)∈ThreeSAT.language ∧ Overall.compress (emit (message φ))=message φ := by
  have ok := Overall.yes (clean φ).encode
  have c := (Overall.viable _).mpr ok
  exact ⟨c,(Overall.verdict _).mpr ok,(success _).mpr c,returns _⟩
theorem exact_task (h : φ.Is3CNF) : task (message φ)=clean φ := by
  rw [task,Overall.Expand.challenge,message,Tandem.middle,Overall.hit,Overall.fixed,
    (Overall.actual _ _).1]
  apply CNF.encode_injective
  rw [←Elevator.Screen.encode,ThreeSAT.reduction,CNF.decode?_encode]
  simp only [Repeat.fixed (typed h)]

theorem every (h : φ.Is3CNF) :
    Nonempty (↥(region (message φ) peak) ≃ₕ ↥(cube φ)) := by
  have e : direct (task (message φ))=answers φ := by rw [exact_task h,ordinary h]
  have f := physical (current φ).1
  unfold Responses at f
  rw [e] at f
  exact ⟨f.trans (compact φ)⟩

open Subdivision (lock graph carrier Mesh)
def panel (G : Flags.Graph) := message (lock G (Spot.Free.board []))
theorem flag (G : Flags.Graph) :
    Nonempty (↥(region (panel G) peak) ≃ₕ ↥(Flags.simplex G)) := by
  obtain ⟨f⟩ := every (Subdivision.typed G (Spot.Free.board []))
  obtain ⟨g⟩ := Subdivision.graph_type G []
  exact ⟨f.trans g⟩

theorem point (G : Flags.Graph) : (Flags.simplex G).Nonempty := by
  let p : Space := fun i => if i=0 then 1 else 0
  refine ⟨p,⟨⟨?_,?_⟩,?_⟩,?_⟩
  · intro i
    unfold p;split <;> simp [Flags.unit]
  · intro i h
    exact ite_eq_right (show i≠0 from ne_of_gt (G.pos.trans_le h))
  · intro i _ j _ h
    by_cases e : i=0
    · subst i
      right;exact ite_eq_right (fun a => by subst j;rw [G.loop] at h;contradiction)
    exact .inl (ite_eq_right e)
  simp [Flags.mass,p,G.pos]

theorem contains_peak (G : Flags.Graph) : (region (panel G) peak).Nonempty := by
  obtain ⟨f⟩ := flag G
  obtain ⟨a,v⟩ := point G
  exact ⟨_,(f.invFun ⟨a,v⟩).2⟩

theorem full_type {V : Type} [Fintype V] (K : Mesh V) :
    let z := panel (graph K)
    Overall.clean z ∧ Elevator.Middle.asks z ∧ emit z∈ThreeSAT.language ∧
    Overall.compress (emit z)=z ∧ (region z peak).Nonempty ∧
    Nonempty (↥(region z peak) ≃ₕ ↥(carrier K)) ∧
    (∀ d, d≠peak → (region z d).Nonempty → ContractibleSpace ↥(region z d)) ∧
    ((∃! d, exceptional z d) ↔ ¬ContractibleSpace ↥(carrier K)) := by
  let G := graph K
  obtain ⟨a,b,c,d⟩ := current (lock G (Spot.Free.board []))
  obtain ⟨f⟩ := flag G
  let H := f.trans (Subdivision.subdivide K).toHomotopyEquiv
  have u := contains_peak G
  refine ⟨a,b,c,d,u,⟨H⟩,fun _ => regular,?_⟩
  constructor
  · rintro ⟨j,v,_⟩ t
    obtain rfl := unique (panel G) j v
    exact v.2 (H.contractibleSpace_iff.mpr t)
  intro k
  exact ⟨peak,⟨u,fun t => k (H.contractibleSpace_iff.mp t)⟩,unique (panel G)⟩

end Top

end
end KnotRoundTrip.Next.Shore.Apex.Single.Fibre
