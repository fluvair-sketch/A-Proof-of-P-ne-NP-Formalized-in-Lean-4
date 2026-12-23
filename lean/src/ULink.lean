import UPyramid
import UTrace
import Mathlib.Data.Fintype.Option

/-! From a single arbitrary input table to its unpinned count.
The ordering of registers can be chosen freely. The data path sees
the input only via the list of reference ties in the test section. -/
namespace KnotRoundTrip.Next.Universal.Link
open KnotRoundTrip.Next.Universal.Small (Test)
open PNP.TriangleSimulation (Probe radius window initial)
open scoped Classical
noncomputable section

variable {I J : Type}
def between (l : List J) (a b : J) : List J :=
  ((l.dropWhile (fun i => decide (i≠a))).tail).takeWhile (fun i => decide (i≠b))

variable [Fintype I]
def pins (R : List I) : List (Wire.Pin I) :=
  ((List.finRange 5).map Sum.inl ++ R.flatMap (fun i => [Wire.bus i false,Wire.bus i true])) ++
    (List.finRange (Wire.pad I)).map (fun j => Sum.inr (Sum.inr j))

def positions (R : List I) (T : List (Test (Wire.Body I))) (nd : T.Nodup) (all : ∀ j, j∈T) :
    Tally.Layout I :=
  let l := pins R
  let total := l.map Sum.inl ++ T.map Sum.inr
  let before := fun a c => decide (l.idxOf c < l.idxOf a)
  { route := { west := before, gap := fun a c => if before a c then between l c a
        else (between l a c).tail.reverse }
    through := fun j i => between total (.inl i) (.inr j)
    order := T
    unique := nd
    complete := all }

/-- A default choice only. Evaluation below is order independent.
For actual printing, enumerate rows, positions and states in order. -/
def layout (I : Type) [Fintype I] : Tally.Layout I :=
  positions Finset.univ.toList Finset.univ.toList (Finset.nodup_toList _) (fun i => by simp)

abbrev Input := PNP.TriangleSimulation.Word
def steps (c : Probe) (w : Input) := 2*radius c.degree w
abbrev Wires (c : Probe) (w : Input) := Net.output (Pyramid.Bank c.size (steps c w))

def gates (c : Probe) (w : Input) := Pyramid.program c.table.op (steps c w)
def seed (c : Probe) (w : Input) :=
  Pyramid.load (steps c w) (Layer.paint (window (1+steps c w) (initial c.table.seed w)
    (-(radius c.degree w:ℤ))))
def start (c : Probe) (w : Input) : Net.State (Wires c w) := Net.pad (seed c w) false
def closed (c : Probe) (w : Input) (d : Tally.Layout (Wires c w)) :=
  Tally.colors d (gates c w) (start c w)
def number (c : Probe) (w : Input) := closed c w (layout _)
def diagram (c : Probe) (w : Input) := Tally.diagram (layout _) (gates c w) (start c w)

theorem one (c : Probe) (w : Input) :
    Net.run (gates c w) (start c w)=Net.pad (seed c w) (decide (c.answer w=1)) := by
  have e := Pyramid.correct c.table.op (steps c w)
    (window (1+steps c w) (initial c.table.seed w) (-(radius c.degree w:ℤ))) false
  simp only [Bool.false_xor] at e
  exact e

theorem fixed (c : Probe) (w : Input) :
    Net.run (gates c w) (start c w)=start c w ↔ c.answer w≠1 := by
  rw [one,start]
  constructor
  · intro h z
    have e : decide (c.answer w=1)=false := congrFun h none
    rw [decide_eq_true z] at e
    contradiction
  intro h;rw [decide_eq_false h]

theorem evaluate (c : Probe) (w : Input) (d : Tally.Layout (Wires c w)) :
    (closed c w d:Small.F)=if c.answer w=1 then 1 else 6 := by
  rw [closed,Tally.return_count]
  by_cases h : c.answer w=1
  · rw [ite_eq_right (mt (fixed c w).mp (not_not.mpr h)),ite_eq_left h]
  rw [ite_eq_left ((fixed c w).mpr h),ite_eq_right h]

theorem invariant (c : Probe) (w : Input) :
    (number c w:Small.F)=if c.answer w=1 then 1 else 6 := evaluate _ _ _

theorem value (c : Probe) (w : Input) : (number c w:Small.F)=1 ↔ c.answer w=1 := by
  rw [invariant]
  by_cases h : c.answer w=1
  · simp [h]
  rw [ite_eq_right h];exact iff_of_false (by decide +kernel) h

theorem size (c : Probe) (w : Input) :
    let n := steps c w
    let u := Fintype.card (Wire.Pin (Wires c w))
    (gates c w).length≤n*(n+1)*(c.size*c.size)+1 ∧
    u≤16+(n+1)*(n+2)*c.size ∧
    Fintype.card (Test (Wire.Body (Wires c w)))=12+(u-5)*u := by
  dsimp only
  refine ⟨Pyramid.size c.table.op _,?_,?_⟩
  · obtain ⟨e,h,_⟩ := Wire.width (Wires c w)
    rw [e,show Fintype.card (Wires c w)=Machine.wires c.size (steps c w)+1 by
      unfold Wires Net.output
      rw [Fintype.card_option,Pyramid.width]]
    have t := Machine.width c.size (steps c w)
    omega
  · change Fintype.card (Fin 12 ⊕ (Wire.Body (Wires c w) × Wire.Pin (Wires c w)))=_
    have e : Fintype.card (Wire.Pin (Wires c w))=5+Fintype.card (Wire.Body (Wires c w)) := by
      unfold Wire.Pin Name
      rw [Fintype.card_sum,Fintype.card_fin]
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_prod,e,Nat.add_sub_cancel_left]

end
end KnotRoundTrip.Next.Universal.Link
