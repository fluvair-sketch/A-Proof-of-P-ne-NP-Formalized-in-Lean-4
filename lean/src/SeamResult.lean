import SeamLedger
import MeshResult

/-! Strong ordinary result. At the SAME complete middle input the
two printed formulas have isomorphic ordered sets of ALL candidate
addresses, with an FP inverse that changes at most one bit of a
payload. All old labels and arithmetic comparisons claimed below are
literal. Their complete cubical realizations can have the homotopy
types of an arbitrary prescribed finite complex versus a point. -/
namespace KnotRoundTrip.Next.Seam
open Flags (Graph base blend unit model high slack face)
open Chambers.Geo (Space)
open unitInterval
open scoped Classical ContinuousMap
noncomputable section
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Spot.Free (board)
open Chambers (width vertex)
open Chambers.Geo (corner cube)
open Spot (proj)
open Flags (wire site read insertAt)
variable {G : Graph} {d : Bool} {w z v : W} {p q r y : Space} {i j : ℕ}

open Thread (candidate best)
open Flags (graph)
open Elevator.Middle (rawQuestion asks)
open Spot.Ordered (reply crown)

def sameData (G : Graph) (w : W) :=
  let z := board w
  let X := text G false z
  let Y := text G true z
  Function.Involutive (rewriteWord G z) ∧ Function.Involutive (perm G z) ∧
  (∀ v, (proofAt G false z v ↔ proofAt G true z (rewriteWord G z v)) ∧
    (rewriteWord G z v).length=v.length ∧
    (∀ j, j≠post G z → Assignment.get (rewriteWord G z v) j=Assignment.get v j) ∧
    Spot.forget z (rewriteWord G z v)=Spot.forget z v ∧
    ∀ t, Spot.k15 (rewriteWord G z v) t ↔ Spot.k15 v t) ∧
  (∀ a, candidate X a ↔ candidate Y (perm G z a)) ∧
  (∀ a b, candidate X a → candidate X b → (perm G z a≤perm G z b ↔ a≤b)) ∧
  ∃ e : X.length=Y.length, tensor G z e Positive.self Positive.self ∧
    tensor G z e (reply crown) (reply crown) ∧ Tickets.rank X=Tickets.rank Y

theorem agreement (G : Graph) (w : W) : sameData G w :=
  ⟨reverse _ _,undo _ _,fun u => ⟨bijective _ false _ _,length _ _ _,fun _ h => rest u h,
    unchanged _ _ _⟩,transports _ false _,fun _ _ => order,bills _ _⟩

def observed (C : W → W) (w : W) :=
  let z := board w
  (∀ b, Elevator.Middle.compress (Residue.blind b w)=z) ∧
  (∀ f : W → W, ¬∀ b, ThreeSAT.Witness (Elevator.Middle.oldForm b).encode
      (f (Elevator.Middle.compress (Residue.blind b w)))) ∧
  (∀ d, emit d z=text (graph z) d z ∧ counted C d z) ∧
  sameData (graph z) w ∧
  (∀ i < 10, route (pair z (Positive.Lap.ticket (emit false z) (name z i)))=
      Positive.Lap.ticket (emit true z) (name z i)) ∧
  Thread.best (emit false z) (name z 0) ∧
  Thread.best (emit true z) (name z 0)

theorem concrete : ∃ C∈FP, (∀ x, Positive.compiled x (C x)) ∧
    ∀ w : W, 8≤w.length → observed C w := by
  obtain ⟨g,_,a⟩ := Thread.build
  obtain ⟨c,b,p⟩ := Positive.build
  exact ⟨c,b,p,fun w h =>
    ⟨fun i => (Residue.independent i w).1,Elevator.Middle.cannot_restore _,
     fun d => ⟨entry d w,ten a p h d⟩,agreement _ _,
     fun i l => fixed_ten w i (by omega),maximum_at _ _,maximum_at _ _⟩⟩

def fibreAt (d : Bool) (z : W) (y : Space) := {p | p∈cube (print d z) ∧ proj z p=y}

theorem realized (H : Graph) :
    let z := Flags.publicBoard H
    Nonempty (↥(cube (print false z)) ≃ₕ ↥(Flags.simplex H)) ∧
    Nonempty (↥(fibreAt false z 0) ≃ₕ ↥(Flags.simplex H)) ∧
    ContractibleSpace ↥(cube (print true z)) ∧
    (∀ y∈cube (Elevator.Middle.expand z), ∀ d, (d=true ∨ y≠0) →
       ContractibleSpace ↥(fibreAt d z y)) := by
  let r := Flags.record H
  have u := topology (graph (board r)) r
  have f (d : Bool) (y : Space) : fibreAt d (board r) y=fibre (graph (board r)) d r y := by
    rw [fibreAt,marked];rfl
  dsimp only [Flags.publicBoard]
  rw [←Flags.known H,marked false (Flags.record H),marked true (Flags.record H),f false 0]
  refine ⟨u.1,u.2.2.1,u.2.1,fun y t d s => ?_⟩
  rw [f];exact u.2.2.2 y t d s

open Subdivision (Mesh carrier panel)
theorem universal {V : Type} [Fintype V] (K : Mesh V) :
    let z := panel K
    Nonempty (↥(cube (print false z)) ≃ₕ ↥(carrier K)) ∧
    Nonempty (↥(fibreAt false z 0) ≃ₕ ↥(carrier K)) ∧
    ContractibleSpace ↥(cube (print true z)) ∧
    (∀ y∈cube (Elevator.Middle.expand z), ∀ d, (d=true ∨ y≠0) →
       ContractibleSpace ↥(fibreAt d z y)) := by
  have u := realized (Subdivision.graph K)
  have s := (Subdivision.subdivide K).toHomotopyEquiv
  exact ⟨⟨u.1.some.trans s⟩,⟨u.2.1.some.trans s⟩,u.2.2⟩

theorem total :
    NPComplete Elevator.Middle.original ∧ Elevator.Middle.language∈P ∧
    (Elevator.Middle.compress∈FP ↔ P=NP) ∧
    (∀ d, emit d∈FP ∧ (∀ z, (print d z).Is3CNF) ∧
      ∀ q t, rawQuestion q t ↔ emit d (Elevator.Middle.compress (pair q t))∈ThreeSAT.language) ∧
    (fun p => rewriteWord (graph (pairFst p)) (pairFst p) (pairSnd p))∈FP ∧
    (fun p => perm (graph (pairFst p)) (pairFst p) (pairSnd p))∈FP ∧
    route∈FP ∧ Thread.Public gate ∧ top∈FP ∧ solve∈FP ∧
    (∀ z a d, (emit d z∈ThreeSAT.language ↔ asks z) ∧ best (emit d z) (top z) ∧
      (solve (pair z a)=[] ↔ ¬Positive.yes (emit d z) a) ∧
      (Positive.yes (emit d z) a → Positive.exhaustive (emit d z) a (solve (pair z a)))) ∧
    ∃ C∈FP, (∀ x, Positive.compiled x (C x)) ∧
      ∀ (V : Type) [Fintype V] (K : Mesh V),
      let z := panel K
      observed C (Flags.record (Subdivision.graph K)) ∧
      Nonempty (↥(cube (print false z)) ≃ₕ ↥(carrier K)) ∧
      Nonempty (↥(fibreAt false z 0) ≃ₕ ↥(carrier K)) ∧
      ContractibleSpace ↥(cube (print true z)) ∧
      (∀ y∈cube (Elevator.Middle.expand z), ∀ d, (d=true ∨ y≠0) →
       ContractibleSpace ↥(fibreAt d z y)) := by
  obtain ⟨m,p,h,_⟩ := Elevator.Middle.independent_result
  obtain ⟨c,b,q,k⟩ := concrete
  exact ⟨m,p,h,fun d => ⟨fast d,exact_three d,fun x t => raw x t d⟩,
    word_fp pairFst_mem_FP pairSnd_mem_FP,perm_fp pairFst_mem_FP pairSnd_mem_FP,
    fast_route,readable_gate,top_fp,fast_solve,fun z a d => ⟨decision d z,best_all d z,result z a d⟩,
    c,b,q,fun _ _ K => ⟨k _ (Flags.enough_slots _),universal K⟩⟩

end
end KnotRoundTrip.Next.Seam
