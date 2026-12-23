import MeshShadow

/-! Uniform ordinary P decision and complete positive answers can
coexist with arbitrary finite homotopy type, and also with a
coordinate projection giving the required homeomorphism. This is
a statement about two restricted compilers for the same P language,
not about a Schaefer constraint family closed under arbitrary reuse. -/
namespace KnotRoundTrip.Next.Subdivision
open Finset
open Chambers.Geo (Space)
open scoped Classical
noncomputable section
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Spot.Free (board)
open Chambers.Geo (cube Space corner)
open Flags (Graph text formula top)
open scoped ContinuousMap
variable {V : Type} [Fintype V] {K : Mesh V} {p q : Space} {x : V → ℝ}
  {i j : ℕ} {a : V}

open Elevator.Middle (asks compress rawQuestion)
def panel (K : Mesh V) := Flags.publicBoard (graph K)

theorem home (G : Graph) :
    Nonempty (↥(project (Flags.graph (Flags.publicBoard G)) (Flags.publicBoard G))
      ≃ₜ ↥(Flags.simplex G)) := by
  have u := (shadow (Flags.graph (Flags.publicBoard G)) (Flags.record G)).trans
    (Flags.normalized (Flags.graph (Flags.publicBoard G)))
  rw [←Flags.known G]
  exact ⟨u⟩

theorem every (K : Mesh V) :
    let z := panel K
    let G := Flags.graph z
    asks z ∧
    Nonempty (↥(project G z) ≃ₜ ↥(carrier K)) ∧
    Nonempty (↥(cube (print z)) ≃ₕ ↥(carrier K)) ∧
    ContractibleSpace ↥(cube (Flags.print true z)) ∧
    (Flags.select z=Spot.Ordered.crown (emit z)) ∧
    (∀ i < 10, ThreeSAT.Witness (emit z) (Spot.Ordered.sample z i)) := by
  let g := graph K
  let r := Flags.record g
  let z := board r
  have j : print z=lock (Flags.graph z) z := graphic _
  have k : Flags.print true z=formula (Flags.graph z) true z := ite_eq_left (Flags.entry _)
  obtain ⟨l⟩ := home g
  have t := Flags.universal g true
  refine ⟨NameSwap.panel_yes _,⟨l.trans (subdivide K)⟩,?_,?_,?_,?_⟩
  · change Nonempty (↥(cube (print z)) ≃ₕ ↥(carrier K))
    rw [j,entire]
    exact ⟨t.some.trans (subdivide K).toHomotopyEquiv⟩
  · change ContractibleSpace ↥(cube (Flags.print true z))
    rw [k];exact unpinned _ _
  · change Flags.select (board r)=Spot.Ordered.crown (emit (board r))
    rw [Flags.select,ite_eq_left (Flags.entry _),Spot.Ordered.crown,Spot.Ordered.crown,
      Shores.span,Shores.span,width,Flags.length true]
  intro i h
  change ThreeSAT.Witness (emit z) _
  have h0 : 8≤r.length := Flags.enough_slots _
  rw [emit,j]
  exact keeps (w:=r) (by omega) _

theorem negative : ∃ z, ¬asks z ∧ cube (print z)=∅ := by
  let z := Elevator.Middle.sample true
  have u : ¬asks z := Elevator.Middle.global_no
  refine ⟨z,u,Set.eq_empty_of_forall_notMem ?_⟩
  intro p t
  have l := (t.2 _ (Chambers.Geo.round p)).2
  apply u
  apply (truth _).mp
  rw [emit,ThreeSAT.encode_mem_language_iff]
  rw [and_iff_right (typed_all _),CNF.satisfiable_iff_functionSatisfiable_internal]
  exact ⟨_,l⟩

theorem public_universal :
    NPComplete Elevator.Middle.original ∧ Elevator.Middle.language∈P ∧
    (compress∈FP ↔ P=NP) ∧ emit∈FP ∧ Flags.emit true∈FP ∧
    Flags.select∈FP ∧ Flags.solve∈FP ∧
    (∀ q t, rawQuestion q t ↔ emit (compress (pair q t))∈ThreeSAT.language) ∧
    (∀ z, (print z).Is3CNF ∧ (emit z).length=(Flags.emit true z).length ∧
      (emit z∈ThreeSAT.language ↔ asks z) ∧
      Thread.best (emit z) (Flags.select z) ∧
      ∀ a, (Positive.yes (emit z) a ↔ Positive.yes (Flags.emit true z) a) ∧
        (Flags.solve (pair z a)=[] ↔ ¬Positive.yes (emit z) a) ∧
        (Positive.yes (emit z) a → Positive.exhaustive (emit z) a (Flags.solve (pair z a)))) ∧
    (∃ z, ¬asks z ∧ cube (print z)=∅) ∧
    ∀ (V : Type) [Fintype V] (K : Mesh V),
      let z := panel K
      Nonempty (↥(cube (print z)) ≃ₕ ↥(carrier K)) ∧
      Nonempty (↥(project (Flags.graph z) z) ≃ₜ ↥(carrier K)) ∧
      ContractibleSpace ↥(cube (Flags.print true z)) := by
  obtain ⟨u,v,s,j,p,h,q,_⟩ := Flags.decision
  refine ⟨u,v,s,uniform,j true,p,h,fun x a => ?_,
    fun z => ⟨typed_all _,width _,truth _,highest _,fun a => ⟨threshold _ _,processed _ _⟩⟩,
    negative,fun _ _ K => ?_⟩
  · rw [q x a true,Flags.answer,truth]
  have e := every K
  exact ⟨e.2.2.1,e.2.1,e.2.2.2.1⟩

end
end KnotRoundTrip.Next.Subdivision
