import CheckedCursor
import TrueFlag

/-! # Read the same repair channel twice, edit it, then restore it

The controls of both commands are pooled yes/no checks. With k=false
this is just the single-cursor command. With k=true it is genuinely
masked by a second verified hit. A certificate supplied to a *test* is
not an answer already owned by the algorithm being tested.
-/
namespace Antagonist
open TwinSheet Geometry TwoCopies CheckedCursor TrueFlag
open scoped Classical
noncomputable section

abbrev State := Pairing × Pairing

def A (H : Archive) (k : Bool) (x : State) : State :=
  (drive x.1 (report H x.2 || k),x.2)

def B (k l : Bool) (x : State) : State := (x.1,drive x.2 (k || l))

def control (H : Archive) (k l : Bool) (x : State) := B k l (B k l (A H k (A H k x)))

def cross (H : Archive) (k l : Bool) (x : State) := B k l (A H k (B k l (A H k x)))

theorem flat (H : Archive) (k l : Bool) (x : State) : control H k l x=x := by
  simp [control,A,B,manual]

theorem second_read {H : Archive} {x : State} (mem : holds H x.2)
    (on : showAt x.2 center=true) (k l : Bool) :
    report H (B k l (A H k x)).2 = (report H x.2 ^^ (k || l)) := signal mem on _

theorem difference (j k l : Bool) :
    ((j || k) ^^ ((j ^^ (k || l)) || k)) = (l && !k) := by cases j <;> cases k <;> cases l <;> decide

theorem law {H : Archive} {x : State} (mem : holds H x.2)
    (target : showAt x.1 center=true) (work : showAt x.2 center=true) (k l : Bool) :
    cross H k l x = (drive x.1 (l && !k), x.2) := by
  simp only [cross,A,B,manual,signal mem work,combine target,difference]

theorem returns {H : Archive} {x : State} (mem : holds H x.2)
    (target : showAt x.1 center=true) (work : showAt x.2 center=true) (k l : Bool) :
    (cross H k l x).2 = x.2 ∧ view (cross H k l x).1 = view x.1 := by
  rw [law mem target work];exact ⟨rfl,display target _⟩

theorem visible_next {H : Archive} {x : State}
    (m1 : holds H x.1) (m2 : holds H x.2)
    (t : showAt x.1 center=true) (w : showAt x.2 center=true) (k l : Bool) :
    report H (cross H k l x).1 = (report H (control H k l x).1 ^^ (l && !k)) := by
  rw [law m2 t w,flat];exact signal m1 t _

def again (H : Archive) (x : State) : State := (x.1,drive x.2 (report H x.1))

theorem relay {H : Archive} {x : State}
    (m1 : holds H x.1) (m2 : holds H x.2)
    (t : showAt x.1 center=true) (w : showAt x.2 center=true) (k l : Bool) :
    report H (again H (cross H k l x)).2 ≠ report H (again H (control H k l x)).2 ↔
    l=true ∧ k=false := by
  have a := visible_next m1 m2 t w k l
  rw [flat,law m2 t w] at a ⊢
  simp only [again,signal m2 w,a]
  exact (by decide : ∀ u v k l : Bool, ((u ^^ (v ^^ (l && !k))) ≠ (u ^^ v) ↔
    l=true ∧ k=false)) _ _ _ _

/-- No semantic bit is a public input. k and l are the results of the
same original verifier on the old batch and one extra candidate. -/
theorem batch {W : Type} (R : W → Prop) (old : List W) (new : W)
    {H : Archive} {x : State} (m1 : holds H x.1) (m2 : holds H x.2)
    (t : showAt x.1 center=true) (w : showAt x.2 center=true) :
    let k := hit R old
    let l := hit R [new]
    report H (again H (cross H k l x)).2 ≠ report H (again H (control H k l x)).2 ↔
      R new ∧ ∀ v ∈ old, ¬R v := by
  dsimp only
  rw [relay m1 m2 t w];simp [hit]
end
end Antagonist
