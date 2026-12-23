import FoldBalance
import ContactJoint

/-!
A single uniform physical run on the complete pressed board decides
the change at a named ticket. Its accuracy on this unbounded family is
compatible with an actual, essential turn in the solution space.
The candidate set is computed before and after the very same step.
-/
namespace KnotRoundTrip.Next.Overall.Fold
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Expand (emit form inside join valid)
open Chambers (vertex width)
open Chambers.Geo (Space cube draw unit corner)
open Thread (candidate Built Public)
open Shores (span payload)
open Register (Gate exactSecond)
open Plain (price sound discarded)
open Flags (co corner_of)
open unitInterval
open scoped Classical ContinuousMap
noncomputable section
variable {z x y w v : W} {a b : TotalAssignment} {i j : ℕ} {d : Bool} {p q : Space}

namespace Row
variable {m : ℕ}

open Cache (Cut ahead Verified machine loading memory clock candidates)
def legal : Set W := Set.range compress
theorem member (m : ℕ) (d : Bool) : panel m d∈legal := ⟨raw m d,rfl⟩

structure AtCut {k : ℕ} (M : TM k) (T : ℕ → ℕ) (m : ℕ) : Prop where
  separates : Cut (panel m false) (panel m true) (cut m)
  prior : Cache.ahead M (panel m false) (panel m true) (cut m)
  before : panel m true ∈ candidates M legal (panel m false) (cut m)
  after : panel m true ∉ candidates M legal (panel m false) (cut m+1)
  equal : memory M (loading M (panel m false) (cut m))=memory M (loading M (panel m true) (cut m))
  different : memory M (loading M (panel m false) (cut m+1))≠memory M (loading M (panel m true) (cut m+1))
  verified : ∀ d, Verified M T (panel m d) (cut m) d
  finished : ∀ d, candidates M legal (panel m d) (42*m+96)={panel m d}

theorem at_cut {k : ℕ} {M : TM k} {T : ℕ → ℕ}
    (run : M.DecidesInTime solved T) (m : ℕ) : AtCut M T m := by
  have c := cut_at m
  obtain ⟨u,_,p,_⟩ := Cache.crosses M (member m false) (member m true) c
  have v := Cache.live M c
  refine ⟨c,v.1,u,p,v.2.1,v.2.2.1,fun d => ?_,fun d => ?_⟩
  · exact Cache.verifies M run (cell m d).2 (complete m d).symm
  rw [←length m d];exact Cache.alone M (member m d)

structure Verdict (g : W → W) (z : W) (d : Bool) : Prop where
  origin : z ∈ legal
  publicYes : Elevator.Middle.asks z
  persistent : ∀ i, emit i z ∈ ThreeSAT.language ∧ compress (emit i z)=z
  ticket : ThreeSAT.Witness (emit true z) (payload (anchor z))
  detected : z∈solved ↔ d=true
  topological : (∃! q, winding z q) ↔ d=true
  changed : review z (anchor z)≠Fold.initial z (anchor z) ↔ d=true
  old : exactAt g false Fold.initial z
  updated : exactAt g true review z
  staleCost : price (emit true z) (g (emit true z)) (delay z)=(if d then 3 else 1)
  updatedLoop : Top.loop (emit true z) (g (emit true z)) (review z)=0
  staleLoop : Top.loop (emit true z) (g (emit true z)) (delay z)=(if d then 2 else 0)

theorem settled {g : W → W} (b : ∀ y, Built y (g y)) (m : ℕ) (d : Bool) :
    Verdict g (panel m d) d := by
  obtain ⟨o,n,_,p,_,u,r,_⟩ := paid b m d
  have f := disputed m d
  have e := changed m d
  exact ⟨member _ _,question _ _,fun i => ⟨f.2.2.2.2 i,Expand.fixed_point _ _⟩,e.2.2,
    f.1,f.2.1,e.1,o,n,p,u,r⟩

theorem simultaneous :
    ∃ g∈FP, (∀ y, Built y (g y)) ∧
    Public Fold.initial ∧ Public review ∧ reliable g true review ∧
    Public delay ∧ reliable g true delay ∧
    ∃ k e : ℕ, ∃ M : TM k, ∃ T : ℕ → ℕ, M.DecidesInTime solved T ∧
      BigO (clock T) (·^e) ∧ (machine M).DecidesInTime solved (clock T) ∧
      Cache.physical (machine M) ∧
      (∀ z, z∈solved ↔ review z (anchor z)≠Fold.initial z (anchor z)) ∧
      ∀ m, AtCut M T m ∧ ∀ d, Verdict g (panel m d) d := by
  obtain ⟨g,f,b⟩ := Thread.build
  have L : solved∈P := FPPred.mem_P improves_fp
  obtain ⟨_,k,M,T,run,t⟩ := Set.mem_iUnion.mp L
  obtain ⟨e,u⟩ := Cache.poly t
  refine ⟨g,f,b,initial_fp,review_fp,honest b,delay_fp,safe_delay b,k,e,M,T,run,u,
    Cache.decides _ run,Cache.schedule _,fun z => ?_,
    fun m => ⟨at_cut run m,settled b m⟩⟩
  have h : Fold.initial z (anchor z)=true := decide_eq_true rfl
  have v : review z (anchor z)=true ↔ ¬improves z := answer _
  rw [h,Ne,v,not_not];rfl
end Row
end
end KnotRoundTrip.Next.Overall.Fold
