import OwnCubePressLine

/-! One address at a time carries the unit diagonal. Although the
first bill is always rank one before extraction, sampling distinct
columns over the real clock gives all M diagonal entries. -/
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

namespace Charges
open Bundle (Record Process)
open Port (Board)
variable {E j l : ℕ} {m : Machines} {q : Process m} {A : TM j}
    {B : Board E} (r : Record q A l B)

def rotate (p : ℕ → Slot E) (t : ℕ) := bar (p t) (fun k => if k=p t then 1 else 0)

theorem rotates (large : 2≤E) :
    ∃ (X : ℕ → Square E) (b : Slot E → Slot E),
      (∀ t, Project (X t) ∧ (X t).rank=1) ∧ (∀ i, b i≠i) ∧
      jump r id X=1 ∧ jump r b X=0 := by
  obtain ⟨p,steps⟩ := point r large
  choose b away using fun i => third large i (p (r.clock i+2))
  refine ⟨rotate p,b,fun t => bar_ok (by simp),fun i => (away i).1,?_,?_⟩
  · ext i j
    obtain ⟨yes,no⟩ := steps j
    by_cases h : i=j <;>
      simp [jump,rotate,bar,yes,Ne.symm no,h,Matrix.one_apply]
  ext i j
  obtain ⟨yes,_⟩ := steps j
  simp [jump,rotate,bar,yes,(away j).1,(away j).2]

theorem next_gap (large : 2≤E) :
    ∃ h, h≠r.last ∧ r.clock h+2≠r.clock r.last+1 := by
  by_cases near : ∃ i, r.clock i+2=r.clock r.last+1
  · obtain ⟨i,time⟩ := near
    obtain ⟨h,off,no⟩ := third large r.last i
    exact ⟨h,off,fun eq => no (r.injective (by omega))⟩
  obtain ⟨h,off,_⟩ := third large r.last r.last
  exact ⟨h,off,fun eq => near ⟨h,eq⟩⟩

def headEntry (t : ℕ) (i : Slot E) : ℤ :=
  if i=r.last then 1 else if i∈opened r t then -1 else 0

def sideEntry (h : Slot E) (i : Slot E) : ℤ :=
  if i=r.last then 1 else if i=h then -1 else 0

def reverse (h : Slot E) (t : ℕ) : Square E :=
  if t=r.clock r.last+1 then (bar r.last (sideEntry r h)).transpose
  else bar r.last (headEntry r t)

def bypass (h i : Slot E) := if i=r.last then h else r.last

theorem good (h : Slot E) (t : ℕ) :
    Project (reverse r h t) ∧ (reverse r h t).rank=1 := by
  unfold reverse;split
  · exact row_ok (by simp [sideEntry])
  exact bar_ok (by simp [headEntry])

theorem anchor (h : Slot E) (t : ℕ) (i : Slot E) :
    reverse r h t i r.last=(headEntry r t i:ℝ) := by
  unfold reverse;split
  · next eq =>
    rw [eq]
    unfold headEntry
    rw [(times r).2.1]
    by_cases live : i=r.last <;> simp [bar,sideEntry,live]
  simp [bar]

theorem other {h z : Slot E} (off : z≠r.last) (t : ℕ) (i : Slot E) :
    reverse r h t i z=if t=r.clock r.last+1 ∧ i=r.last ∧ z=h then -1 else 0 := by
  by_cases key : t=r.clock r.last+1 <;> by_cases row : i=r.last <;>
    by_cases dest : z=h <;> simp [reverse,bar,sideEntry,key,row,dest,off] <;>
      exact fun bad => (off (dest.trans bad)).elim
end Charges

end
end CoastlineQ.Own.Cube.OriginCut.Press
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Charges.rotates
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Charges.next_gap
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Charges.good
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Charges.anchor
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Charges.other
