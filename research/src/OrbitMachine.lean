import TapeLimit

/-! # The same autonomous machine at every tick

The controller reads the current JOINT lift. It is not a selector on
the bare exterior. The backward map is a left inverse, i.e. it restores
a genuine past on the image, not an asserted predecessor for all states.
-/
namespace OrbitMachine
open LivePairs CheckedMenu FullExterior PrefixMotion FixedSheet TapeLimit Filter
open scoped Classical
noncomputable section
abbrev State := Joint × Lift

def valid (s : State) := over s.1 (s.1.map Prod.fst) ∧ opposed (s.1.map Prod.fst) s.2

def bit (j : Joint) := decide (holds j [true])

def step (s : State) : State :=
  (shift s.1 [bit s.1],push s.2 [bit s.1])

def backQ (q : Query) : Query := (q.1,q.2.dropLast)
def back (s : State) : State :=
  (s.1.map (fun r => (backQ r.1,r.2)),s.2.map backQ)

theorem delete (q : Query) (b : Bool) : backQ (LiveFork.child q b)=q := by
  simp [backQ,LiveFork.child,LiveFork.append]

theorem reverse (s : State) : back (step s)=s := by
  have left (b : Bool) : (fun r : FixedSheet.Row => (backQ (LiveFork.append r.1 [b]),r.2)) = id := by
    funext r;change (backQ (LiveFork.child r.1 b),r.2)=r;rw [delete]
  have right (b : Bool) : (fun q : Query => backQ (LiveFork.append q [b])) = id :=
    funext fun q => delete q b
  change ((shift s.1 [bit s.1]).map (fun r => (backQ r.1,r.2)),
    (push s.2 [bit s.1]).map backQ)=s
  rw [shift,push,Ultrafilter.map_map,Ultrafilter.map_map]
  change (s.1.map (fun r => (backQ (LiveFork.append r.1 [bit s.1]),r.2)),
    s.2.map (fun q => backQ (LiveFork.append q [bit s.1]))) = s
  rw [left,right,Ultrafilter.map_id,Ultrafilter.map_id]

theorem injective : Function.Injective step := Function.LeftInverse.injective reverse

theorem undo (s : State) (n : ℕ) : back^[n] (step^[n] s)=s := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply' step,Function.iterate_succ_apply back,reverse,ih]

theorem combine (h : Joint) (s t : Word) : shift (shift h s) t = shift h (s++t) := by
  unfold shift;rw [Ultrafilter.map_map];congr 1
  funext r;simp [LiveFork.append]

theorem first (h : Joint) (s : Word) : bit (shift h s)=decide (holds h (s++[true])) := by
  unfold bit;apply decide_eq_decide.mpr
  change (∀ᶠ r in (h : Filter FixedSheet.Row), Follow.Ext
    (LiveFork.append (LiveFork.append r.1 s) [true]) r.2) ↔ _
  simp [holds,LiveFork.append]

theorem evolves (h : Joint) (v : Lift) (n : ℕ) :
    step^[n] (h,v) = (shift h (walk h n),push v (walk h n)) := by
  induction n with
  | zero =>
    have e : (fun r : FixedSheet.Row => (LiveFork.append r.1 [],r.2)) = id := by
      funext r;simp [LiveFork.append]
    rw [Function.iterate_zero_apply,walk,shift,e,Ultrafilter.map_id,unchanged]
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,walk];simp only [step,first,combine,PrefixMotion.join]

variable {u v : Lift} {h : Joint}

theorem invariant (a : opposed u v) (base : over h u) (n : ℕ) :
    valid (step^[n] (h,v)) ∧ (step^[n] (h,v)).1.map Prod.snd=h.map Prod.snd := by
  have k := carried a base n
  obtain ⟨tr,eq⟩ := transfer base k
  rw [evolves];refine ⟨?_,eq⟩
  change over _ ((shift h (walk h n)).map Prod.fst) ∧
    opposed ((shift h (walk h n)).map Prod.fst) _
  rw [tr.1];exact ⟨tr,moves a base k⟩

theorem restart (s : State) (ok : valid s) (n : ℕ) : valid (step^[n] s) :=
  (invariant ok.2 ok.1 n).1

/-- This theorem needs an opposed root. Existence of a valid machine
state would conversely already supply that opposed pair. -/
theorem entrance : (∃ s, valid s) ↔ PNP.ArithmeticTransfer.SourceTransfer := by
  rw [DefectStream.opposite]
  constructor
  · rintro ⟨s,_,a⟩;exact ⟨_,_,a⟩
  · rintro ⟨u,v,a⟩
    obtain ⟨h,mem⟩ := FixedSheet.lift a.2.1
    exact ⟨_,(invariant a mem 0).1⟩
end
end OrbitMachine
