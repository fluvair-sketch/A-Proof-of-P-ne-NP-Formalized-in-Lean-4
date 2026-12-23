import Calibrate

/-! # Exact relative state of a moving bank

Global complement is ignored. All the relations to one chosen index are
sufficient for arbitrary continuation, including if that index is a target.
It is a coordinate system, NOT an immobile reference. -/
namespace MemoryQuotient
open Calibrate TwinSheet TwoCopies Geometry Rectangle
variable {I : Type}

def rel (p : Calibrate.Vector I) (o : I) := fun i => Calibrate.read p o i
def complement (p : Calibrate.Vector I) : Calibrate.Vector I := fun i => !p i

theorem minimal_two (p : Calibrate.Vector Bool) (i j : Bool) :
    Calibrate.read p i j = (decide (i≠j) && Calibrate.read p false true) := by
  cases i <;> cases j <;> simp [Calibrate.read,Bool.xor_comm]

theorem relative_iff (o : I) (p q : Calibrate.Vector I) :
    rel p o = rel q o ↔ q=p ∨ q=complement p := by
  constructor
  · intro eq
    have e (i) : (p o ^^ p i) = (q o ^^ q i) := congrFun eq i
    by_cases same : p o = q o
    · left;funext i
      exact (by decide : ∀ a b x y : Bool, a=b → (a ^^ x)=(b ^^ y) → y=x) _ _ _ _ same (e i)
    · right;funext i
      exact (by decide : ∀ a b x y : Bool, a≠b → (a ^^ x)=(b ^^ y) → y=(!x)) _ _ _ _ same (e i)
  · rintro (rfl|rfl)
    · rfl
    · funext i;exact (by decide : ∀ u v : Bool, (u ^^ v) = ((!u) ^^ (!v))) _ _

theorem paid_once (p : Calibrate.Vector I) (o : I) (g : Gate I) :
    select p g = !(rel p o g.left ^^ rel p o g.right) := by
  unfold select rel Calibrate.read
  exact (by decide : ∀ a b c : Bool, (!(b ^^ c)) = !((a ^^ b) ^^ (a ^^ c))) _ _ _

def other (z : Bank I) : Bank I := fun i => mate (z i)
def screen (z : Bank I) := fun i => view (z i)

theorem values (z : Bank I) : pages (other z) = complement (pages z) :=
  funext fun i => toggle (z i)

theorem identical (z : Bank I) : screen (other z) = screen z :=
  funext fun i => snapshot (z i)

theorem exactly (z t : Bank I) (o : I) :
    screen z = screen t ∧ rel (pages z) o = rel (pages t) o ↔ t=z ∨ t=other z := by
  constructor
  · rintro ⟨s,e⟩
    rcases (relative_iff _ _ _).mp e with h|h
    · left;funext i
      exact TwoCopies.exact_state (congrFun s.symm i) (congrFun h i)
    · right;funext i
      rw [← values] at h
      exact TwoCopies.exact_state (congrFun (s.symm.trans (identical z).symm) i) (congrFun h i)
  · rintro (rfl|rfl)
    · exact ⟨rfl,rfl⟩
    · exact ⟨(identical _).symm,(relative_iff _ _ _).mpr (Or.inr (values _))⟩

variable [DecidableEq I]

theorem covariant (p : Calibrate.Vector I) (g : Gate I) :
    step (complement p) g = complement (step p g) := by
  have sel : select (complement p) g = select p g := by
    unfold select Calibrate.read complement
    exact (by decide : ∀ a b : Bool, (!((!a) ^^ (!b))) = !(a ^^ b)) _ _
  funext i
  rw [step,sel]
  by_cases e : i=g.dst <;> simp [e,complement,step]

theorem path_symmetry (e : Cell) (z : Bank I) (g : Gate I) :
    physical e (other z) g = other (physical e z g) := by
  have eq : orders e (pages (other z)) g = orders e (pages z) g := by
    rw [values,orders,orders,paid_once _ g.dst,paid_once (pages z) g.dst]
    rw [show rel (complement (pages z)) g.dst = rel (pages z) g.dst from
      ((relative_iff _ _ _).mpr (Or.inr rfl)).symm]
  have both (P : Pairing) (w : List JointMove.Command) :
      JointMove.walk (mate P) w = mate (JointMove.walk P w) := by
    induction w generalizing P with
    | nil => rfl
    | cons x w ih =>
      change JointMove.walk (JointMove.move (mate P) x) w = _
      rw [commute];exact ih _
  funext i
  by_cases h : i=g.dst
  · subst i;rw [at_target,eq];exact (both _ _).trans (congrArg mate (at_target e z g).symm)
  · simp [physical,h,other]

/-- Co-moving reference correction. The two endpoint tests cancel when
both controls and target are simultaneously globally complemented. -/
def down (d : Calibrate.Vector I) (o : I) (g : Gate I) := rel (step d g) o

theorem quotient (p : Calibrate.Vector I) (o : I) (g : Gate I) :
    down (rel p o) o g = rel (step p g) o := by
  have eq : rel p o = p ∨ rel p o = complement p := by
    cases h : p o
    · left;funext i;simp [rel,Calibrate.read,h]
    · right;funext i;simp [rel,Calibrate.read,h,complement]
  unfold down
  rcases eq with e|e
  · rw [e]
  · rw [e,covariant];exact ((relative_iff _ _ _).mpr (Or.inr rfl)).symm

theorem track (p : Calibrate.Vector I) (o : I) (w : List (Gate I)) :
    w.foldl (fun x g => down x o g) (rel p o) = rel (play p w) o := by
  induction w generalizing p with
  | nil => rfl
  | cons g w ih => rw [List.foldl_cons,quotient]; exact ih _
end MemoryQuotient
