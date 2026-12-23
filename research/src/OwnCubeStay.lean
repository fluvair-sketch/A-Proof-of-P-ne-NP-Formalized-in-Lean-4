import OwnCubeFence
import OwnCubeMain

/-! Every physically realized board test is invariant on the
whole equal-length owner block, even for another circuit and even
if the same test is not reached by the other run. A different code
with that unique defect cannot transport a passing copy either. -/
namespace CoastlineQ.Own.Cube.Migrate
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next Feedback.Native
open FinalWeave.Cube
open Port PNP.Replay
open scoped Classical
noncomputable section

variable {k n E : ℕ} (A : TM k) {i j : ℕ} {x : Qualified A}
  {r c : W} {b : Board E}

def Stable (i j : ℕ) (r : W) :=
  ∀ C : RawCircuit, demand (Shore.page A i) C.encode r ↔ demand (Shore.page A j) C.encode r

theorem at_real (norm : Reset.marked A) (pos : 0<x.val) (other : 0<j)
    (same : Same A x.val j) (step : Bare.RealAt A x.val n r) : Stable A x.val j r := by
  obtain ⟨z,y,path,_,dec⟩ := step
  have orig : z.input.head=Park.origin A := DonorHead.head A norm x path
  intro C
  rw [demand_iff,demand_iff,On,On]
  have le : ¬Across A x.val j (Coast.Native.viewMeta z).inputHead := by
    change ¬Across A x.val j z.input.head
    rw [orig]
    exact Pinned.outside A pos other
  rw [keep A same C (m:=Coast.Native.viewMeta z) (a:=Slice.heads (Coast.Native.viewMeta y))
    (v:=Slice.fields z y) (t:=n) dec le]

theorem fixed_board (norm : Reset.marked A) (pos : 0<x.val) (other : 0<j)
    (same : Same A x.val j) (own : Origin A x b) (i : Slot E) :
    Stable A x.val j (b.row i) := by
  obtain ⟨_,t,_,e⟩ := own
  obtain ⟨u,v,_,p,s,a,_⟩ := (e i).2.2
  refine at_real A (x:=x) norm pos other same (n:=t i) ⟨u,v,p,s,?_⟩
  change decode A x.val (b.row i) = some (.closure (t i) (Coast.Native.viewMeta u)
    (Slice.heads (Coast.Native.viewMeta v)) (Slice.fields u v))
  rw [decode,Shore.time_level]
  exact a

def Remains (p : W) (q : W) (r : W) :=
  ∀ c : W, Fault p c r → c.length≤q.length^3 ∧ ¬demand q c r

theorem persists (real : Shore.real A i) (big : 131072≤(Shore.page A i).length)
    (same : Same A i j) (fix : Stable A i j r) : Remains (Shore.page A i) (Shore.page A j) r := by
  intro c only
  obtain ⟨C,rfl⟩ := syntactic A real big only
  exact ⟨only.1.trans_eq (congrArg (fun z : ℕ => z^3) same),
    fun ok => (only.2.2 r only.2.1).mpr rfl ((fix C).mpr ok)⟩

def Portable (b : Board E) (q : W) :=
  (∀ i, Remains b.page q (b.row i)) ∧
  ∀ i z, demand q (b.codes i).encode (b.row z) ↔ z≠i

theorem transport_board (norm : Reset.marked A) (pos : 0<x.val) (other : 0<j)
    (big : 131072≤(Shore.page A x.val).length)
    (same : Same A x.val j) (own : Origin A x b) : Portable b (Shore.page A j) := by
  have page : b.page=Shore.page A x.val := own.1
  have all := fixed_board A norm pos other same own
  refine ⟨fun i => ?_,fun i z => ?_⟩
  · rw [page]
    exact persists A x.property big same (all i)
  rw [←all z,←page,cell,ne_eq,b.distinct.eq_iff]

theorem core_row (norm : Reset.marked A) (pos : 0<x.val) (other : 0<j)
    (big : 131072≤(Shore.page A x.val).length)
    (same : Same A x.val j) (own : Origin A x b)
    {F R : W → W} (fav : Prefers F) (audit : Crossing.contest R)
    {T : Finset W} (core : Core b.page T) (i : Slot E) :
    let z := b.row i
    let u := Feedback.Native.print F b.page (T.erase z).toList
    defend R b.page u=z ∧ u.length≤(Shore.page A j).length^3 ∧
      ¬demand (Shore.page A j) u z := by
  have page : b.page=Shore.page A x.val := own.1
  have no : b.page∉Shore.Q := fun h => Shore.no x.property (page ▸ h)
  obtain ⟨_,one,eq⟩ := face_exact b.valid no fav audit core (member.mpr (compulsory (main_row b i)))
  exact ⟨eq,(transport_board A norm pos other big same own).1 i _ one⟩

end
end CoastlineQ.Own.Cube.Migrate
#print axioms CoastlineQ.Own.Cube.Migrate.fixed_board
#print axioms CoastlineQ.Own.Cube.Migrate.transport_board
#print axioms CoastlineQ.Own.Cube.Migrate.core_row
