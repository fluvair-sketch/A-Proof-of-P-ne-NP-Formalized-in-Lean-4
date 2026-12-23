import FlagTensor

/-! Ordinary full-access result. The two reverse maps are fixed
before the graph. The original NP-complete language and the
cost of the front compression are unchanged. Both sides permit
the same FP answers at every threshold on every public input,
including negative instances. No oracle or program trace is needed. -/
namespace KnotRoundTrip.Next.Flags
open Complexity Complexity.SAT BarrierRoundTrip
open Elevator.Middle (W)
open Chambers (width vertex)
open Chambers.Geo (Space cube corner)
open Spot (spare proj cut)
open Spot.Ordered (code)
open unitInterval
open scoped Classical
noncomputable section
variable {G : Graph} {z w : W} {d : Bool} {x y p : Space} {i j : ℕ} {a : TotalAssignment}
open TapeCuts (skip)
open Spot (project rest data)
open Spot.Free (board)

open scoped ContinuousMap
open Spot.Ordered (move perm)
open Elevator.Middle (compress rawQuestion)
open Thread (candidate)

def sameData (G : Graph) (w : W) :=
  let z := board w
  let X := text G false z
  let Y := text G true z
  (∀ v, ThreeSAT.Witness Y (move v) ↔ ThreeSAT.Witness X v) ∧
  (∀ a, candidate X a ↔ candidate Y (exchange a)) ∧
  (∀ a b, candidate X a → candidate X b → (exchange a≤exchange b ↔ a≤b)) ∧
  (∀ v, Spot.forget z (move v)=Spot.forget z v ∧ ∀ s,Spot.k15 (move v) s ↔ Spot.k15 v s) ∧
  (∀ i, perm (name z i)=name z i ∧ exchange (name z i)=name z i) ∧
  (∃ e : X.length=Y.length, tensor e Positive.self Positive.self ∧
      tensor e (Spot.Ordered.reply Spot.Ordered.crown) (Spot.Ordered.reply Spot.Ordered.crown) ∧
      Tickets.rank X=Tickets.rank Y)

theorem paired (G : Graph) (w : W) : sameData G w :=
  ⟨recode _ _,correspondence _ false _,fun _ _ => order,Spot.Ordered.listed _,
    same_ten _,identical _ _⟩

def exposed (G : Graph) (C : W → W) :=
  let w := record G
  let z := publicBoard G
  (∀ c, compress (Residue.blind c w)=z) ∧
  (∀ h : W → W, ¬∀ c, ThreeSAT.Witness (Elevator.Middle.oldForm c).encode
      (h (compress (Residue.blind c w)))) ∧
  (∀ d, emit d z=text (graph z) d z ∧ counted C d z) ∧
  sameData (graph z) w ∧
  (∃! y, exception (graph z) w y) ∧
  ContractibleSpace ↥(lower (graph z) false w 0) ∧
  (∀ d, Nonempty (↥(top (graph z) d z) ≃ₕ ↥(simplex G))) ∧
  (∀ y∈cube (Elevator.Middle.expand z), ContractibleSpace ↥(fiber (graph z) true z y)) ∧
  ((copy (graph z) true w).HomotopicWith (target (graph z) true w) stays)

theorem examples :
    ∃ C∈FP, (∀ x, Positive.compiled x (C x)) ∧ ∀ G, exposed G C := by
  obtain ⟨g,_,a⟩ := Thread.build
  obtain ⟨c,b,p⟩ := Positive.build
  refine ⟨c,b,p,fun H => ?_⟩
  let w := record H
  let G := graph (board w)
  have t := geometry G w
  exact ⟨fun i => (Residue.independent i w).1,Elevator.Middle.cannot_restore _,
    fun d => ⟨source d w,ten a p (enough_slots H) d⟩,paired G w,t.1,t.2.2.1,universal H,
    t.2.1,all_at_once G true w⟩

theorem conclusion :
    NPComplete Elevator.Middle.original ∧ Elevator.Middle.language∈P ∧
    (compress∈FP ↔ P=NP) ∧
    (∀ d, emit d∈FP ∧ (∀ z, (print d z).Is3CNF) ∧
        (∀ q t, rawQuestion q t ↔ emit d (compress (pair q t))∈ThreeSAT.language)) ∧
    exchange∈FP ∧ Function.Involutive exchange ∧ move∈FP ∧ Function.Involutive move ∧
    Thread.Public gate ∧ select∈FP ∧ solve∈FP ∧
    (∀ z a d, Thread.best (emit d z) (select z) ∧
      (solve (pair z a)=[] ↔ ¬Positive.yes (emit d z) a) ∧
      (Positive.yes (emit d z) a → Positive.exhaustive (emit d z) a (solve (pair z a)))) ∧
    ∃ C∈FP, (∀ x, Positive.compiled x (C x)) ∧ ∀ G, exposed G C := by
  obtain ⟨m,l,h,r,p,f,t,v⟩ := decision
  exact ⟨m,l,h,fun d => ⟨r d,every d,fun q x => t q x d⟩,
    quick,undo,Spot.Ordered.fast,Spot.Ordered.twice,readable_gate,p,f,v,examples⟩

end
end KnotRoundTrip.Next.Flags
