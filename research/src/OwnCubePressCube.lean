import OwnCubePressOrder

/-! Use exactly the old eight labelled corners. At (i,j) ask
whether a supported candidate for row i passes the original
test j. The current witness is shared by the two predicates in
that existential. No external toggle of a K15 cell is postulated. -/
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
open FinalWeave.Kernel (Panel)
open Bundle (Record Process)
open Port (Board)
variable {p : Bits} {n E : ℕ} (s : Supply) (P : Pairs p n) (z : Bits)
    (f : Slot E → Input n) (e : Corner ↪ Slot E)

def row (i h : Corner) := queryWord P (f (e i)) (f (e h))
def Related (lock : Bool) (i h : Corner) :=
  if lock then firstNP (middle P z) (row P f e i h) else firstP (middle P z) (row P f e i h)

def cube (lock : Bool) : Panel := fun i j =>
  decide (∃ h, Related P z f e lock i h ∧ h≠j)

def realCube (d lock : Bool) : Panel := fun i j =>
  decide (∃ h, observe s d lock (middle P z) (row P f e i h)=true ∧ h≠j)

def twist := cube P z f e false ≠ cube P z f e true
def mismatch := ∃ i h, firstP (middle P z) (row P f e i h) ∧
    ¬firstNP (middle P z) (row P f e i h)

theorem physical_cube (d lock : Bool) : realCube s P z f e d lock=cube P z f e lock := by
  funext i j
  apply Bool.eq_iff_iff.mpr
  rw [realCube,cube,decide_eq_true_iff,decide_eq_true_iff]
  apply exists_congr
  intro h
  apply and_congr_left
  intro _
  have a := physical s P z (f (e i)) (f (e h)) d d
  cases lock
  · exact a.1
  exact a.2.1

theorem constrained (inj : Function.Injective f) (i h : Corner) :
    Related P z f e true i h ↔ i=h := by
  have both := crossed P z (f (e i)) (f (e h))
  exact both.2.1.trans (inj.eq_iff.trans e.injective.eq_iff)

theorem released (inj : Function.Injective f) (i h : Corner) :
    Related P z f e false i h ↔ i=h ∨ z∈SAT.language := by
  have both := crossed P z (f (e i)) (f (e h))
  exact both.1.trans (or_congr (inj.eq_iff.trans e.injective.eq_iff) Iff.rfl)

theorem pinned (inj : Function.Injective f) (i j : Corner) :
    cube P z f e true i j=true ↔ i≠j := by
  simp only [cube,decide_eq_true_iff,constrained P z f e inj]
  simp

theorem free (inj : Function.Injective f) (i j : Corner) :
    cube P z f e false i j=true ↔ i≠j ∨ z∈SAT.language := by
  simp only [cube,decide_eq_true_iff,released P z f e inj]
  constructor
  · rintro ⟨h,rfl|sat,ne⟩
    · exact .inl ne
    exact .inr sat
  rintro (ne|yes)
  · exact ⟨i,.inl rfl,ne⟩
  obtain ⟨h,diff⟩ := exists_ne j
  exact ⟨h,.inr yes,diff⟩

theorem crossed_iff (inj : Function.Injective f) :
    (mismatch P z f e ↔ z∈SAT.language) ∧ (twist P z f e ↔ z∈SAT.language) := by
  constructor
  · constructor
    · rintro ⟨i,h,yes,no⟩
      exact ((crossed P z (f (e i)) (f (e h))).2.2.mp ⟨yes,no⟩).2
    intro yes
    let i : Corner := (false,false,false)
    let j : Corner := (true,false,false)
    exact ⟨i,j,((crossed P z (f (e i)) (f (e j))).2.2.mpr
      ⟨fun eq => (by decide : i≠j) (e.injective (inj eq)),yes⟩)⟩
  constructor
  · intro turned
    by_contra no
    apply turned
    funext i j
    apply Bool.eq_iff_iff.mpr
    rw [free P z f e inj,pinned P z f e inj,or_iff_left no]
  intro yes same
  let i : Corner := (false,false,false)
  have on := (free P z f e inj i i).mpr (.inr yes)
  rw [same] at on
  exact (pinned P z f e inj i i).mp on rfl

variable {j l : ℕ} {m : Machines} {q : Process m} {A : TM j} {b : Board E}
    (r : Record q A l b)

theorem original (i k : Corner) : Plate.original r e i k=true ↔ i≠k := by
  have valid : Shore.page A l∈Shore.dom := NativeSafety.uniformCompactDomain_own _ _
  rw [Plate.original,decide_eq_true_iff,(r.correct (e i)).pass valid]
  exact ⟨fun ne eq => ne (by rw [eq]),fun ne eq => ne (e.injective (b.distinct eq)).symm⟩

theorem real_check (lock : Bool) (i k : Corner) :
    cube P z f e lock i k=true ↔
      ∃ h, Related P z f e lock i h ∧
      Feedback.Native.demand (Shore.page A l) (r.code (e h)).encode (b.row (e k)) := by
  rw [cube,decide_eq_true_iff]
  refine exists_congr fun h => and_congr_right fun _ => ?_
  have hit := original e r h k
  rw [Plate.original,decide_eq_true_iff] at hit
  exact hit.symm

theorem same_initial (inj : Function.Injective f) :
    cube P z f e true=Plate.original r e := by
  funext i k
  exact Bool.eq_iff_iff.mpr ((pinned P z f e inj i k).trans (original e r i k).symm)

end
end CoastlineQ.Own.Cube.OriginCut.Press
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.physical_cube
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.crossed_iff
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.original
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.real_check
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.same_initial
