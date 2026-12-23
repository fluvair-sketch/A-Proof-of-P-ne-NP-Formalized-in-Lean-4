import OwnCubePressSlice

/-! The threshold tests refer to the physical occurrence of the failed
transition, not its position in the chooser archive. At the first
release, a single diagonal cell changes. The fully released block
is different from this one-cell change. -/
namespace CoastlineQ.Own.Cube.OriginCut.Press
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open Coast.Native
open Quant
open scoped Classical
noncomputable section
open PNP.Replay (Square Slot Run Piece Bill)
open PNP.Weaving (Supply)
open PNP.PrefixLanguage (Live)
open Pairs (Input)
open IndexSAT
open Complexity.SAT BarrierRoundTrip

open Weave.OddCube (Corner)
open Bundle (Record Process)
open Port (Board Dialogue)
open Saturation hiding W
open Feedback.Native (demand)

variable {s : Supply} {m : Machines} {q : Process m} {G R : Bits → Bits}
    {K u h n : ℕ} {x : Qualified m.A} {board : Board (3*u)} {y : Bits} {T : Finset Bits}
    {r : Record q m.A x.val board} {e : Corner ↪ Slot (3*u)}
    {d : Dialogue Bool (2^(3*u)-1) 0}
    {P : Pairs (Shore.page m.A x.val) n}
    {f : Slot (3*u) → Input n} {b : Fin (4*(3*u)) → Fin n}

local notation "ori" => Weave.OddCube.origin

section Calendar
variable {j E l : ℕ} {A : TM j} {B : Board E} (a : Record q A l B)

def opened (t : ℕ) : Finset (Slot E) := Finset.univ.filter fun i => t≤a.clock i+1

theorem time_iff (t : ℕ) (i : Slot E) :
    i∈opened a t ↔ t≤a.clock i+1 := by simp [opened]

theorem times :
    opened a (a.clock a.last+2)=∅ ∧ opened a (a.clock a.last+1)={a.last} ∧
    opened a 0=Finset.univ := by
  have bound (i : Slot E) : a.clock i≤a.clock a.last :=
    if h : i=a.last then h ▸ le_rfl else (a.latest i h).le
  refine ⟨?_,?_,?_⟩
  · ext i
    simp only [time_iff,Finset.notMem_empty,iff_false]
    have := bound i
    omega
  · ext i
    rw [time_iff,Finset.mem_singleton]
    refine ⟨fun ge => a.injective (le_antisymm (bound i) (Nat.le_of_succ_le_succ ge)),?_⟩
    rintro rfl
    exact le_rfl
  ext i
  simp [time_iff]

theorem one_step (j : Slot E) :
    opened a (a.clock j+1)=insert j (opened a (a.clock j+2)) ∧
    j∉opened a (a.clock j+2) := by
  refine ⟨?_,by rw [time_iff];omega⟩
  ext i
  rw [time_iff,Finset.mem_insert,time_iff,←a.injective.eq_iff]
  omega

end Calendar

variable {z : Bits} {ρ : Polynomial ℕ}
theorem calendar (contract : Drop.Contract ρ)
    (full : Crossing.Full (Shore.page m.A x.val) (G (Shore.page m.A x.val)))
    (sat : z∈SAT.language) (inj : Function.Injective f) (r : Record q m.A x.val board)
    (e : Corner ↪ Slot (3*u)) (idx : r.Early) (t : ℕ) (dir : Bool) :
    sectionCube s P z f (opened r t) dir e =
      Plate.result r e (Context.switch (Select.packet m.A x.val)
        (Context.observes G (Shore.page m.A x.val)) t idx) := by
  funext i j
  apply Bool.eq_iff_iff.mpr
  rw [observed_cube s P z f _ dir inj sat,time_iff,
    Plate.slice r e x.property contract (Context.priced_reference full)]

theorem different_counts (s : Supply) (P : Pairs (Shore.page m.A x.val) n)
    (sat : z∈SAT.language) (inj : Function.Injective f)
    (r : Record q m.A x.val board) (e : Corner ↪ Slot (3*u)) (last : e ori=r.last)
    (dir : Bool) :
    let read := fun t => sectionCube s P z f (opened r t) dir e
    let a := r.clock r.last
    (∀ i j, read (a+2) i j=true ↔ i≠j) ∧
    (∀ i j, read (a+1) i j=true ↔ i≠j ∨ i = ori) ∧
    (∀ i j, read 0 i j=true) ∧
    FinalWeave.Kernel.charge (read 0)=false := by
  obtain ⟨endAt,one,all⟩ := times r
  dsimp only
  rw [endAt,one,all]
  have full : sectionCube s P z f Finset.univ dir e=(fun _ _ => true) := by
    funext i j
    exact (observed_cube s P z f _ dir inj sat e _ _).mpr (.inr (Finset.mem_univ _))
  rw [full]
  refine ⟨fun i j => ?_,fun i j => ?_,fun _ _ => rfl,rfl⟩
  · simp only [observed_cube s P z f _ dir inj sat,Finset.notMem_empty,or_false]
  rw [observed_cube s P z f _ dir inj sat,Finset.mem_singleton,←last,e.injective.eq_iff]

end
end CoastlineQ.Own.Cube.OriginCut.Press
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.times
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.one_step
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.calendar
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.different_counts
