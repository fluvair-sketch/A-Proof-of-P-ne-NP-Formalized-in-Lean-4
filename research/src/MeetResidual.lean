import Lean
import Mathlib.Basic.ExistsUnique

/-! # Two-step meetings and residual readings

A meeting uses specified intermediate labels, not arbitrary rewrites.
The graph claims below are at the level of full Boolean functions. The
separate ANF checker verifies the concrete archived circuits and the new
intermediate wires. No complexity separation is used as a hypothesis.
-/
namespace MeetResidual

abbrev Label (I : Type) := I → Bool
structure Node (I : Type) where
  output : Label I
  target : Label I

variable {I Z : Type}

def edge (c d : Node I) := c.target = d.output

def common (a b : Node I) := ∃ e : Node I, edge a e ∧ edge b e

/-- The same fixed injective tag is applied independently to each side. -/
def middle (tag : Z → Label I) (q : Node I) (z : Z) : Node I := ⟨q.target,tag z⟩
def last (tag : Z → Label I) (out : Label I) (z : Z) : Node I := ⟨tag z,out⟩

theorem first_edge (tag : Z → Label I) (c : Node I) (x : Z) : edge c (middle tag c x) := rfl

theorem meet_iff (tag : Z → Label I) (inj : ∀ a b, tag a=tag b → a=b)
    (c d : Node I) (x y : Z) : common (middle tag c x) (middle tag d y) ↔ x=y := by
  constructor
  · rintro ⟨e,l,r⟩;exact inj x y (Eq.trans l (Eq.symm r))
  · rintro rfl;exact ⟨last tag c.output x,rfl,rfl⟩

theorem forget (r : Label I) (c d : Node I) (x y : Z) :
    common (middle (fun _ => r) c x) (middle (fun _ => r) d y) :=
  ⟨⟨r,c.output⟩,rfl,rfl⟩

/-- Synchronous merging and following the initial edge of the SAME
fixed rule are different requirements. -/
theorem adjacent {X : Type} (step : X → X) (noLoop : ∀ x, step x ≠ x)
    (a : Nat → X) (moves : ∀ n, a (n+1) = step (a n)) (n : Nat) : a (n+1) ≠ a n := by
  rw [moves];exact noLoop _

/-- Meeting at the intermediate targets and the two independent edge
checks on the crossed terminal: all letters denote bits at ONE address. -/
theorem crossing (r ux vx uy vy : Bool) :
    let A := xor r (xor ux vx)
    let B := xor r (xor uy vy)
    let E := xor r (xor uy vx)
    xor A E = xor ux uy ∧ xor B E = xor vx vy := by
  cases r <;> cases ux <;> cases vx <;> cases uy <;> cases vy <;> decide

/-- For two legal forward steps to the same E the *difference* of
corrections is the sum of the two initial mutual-edge discrepancies. -/
theorem corrections (oc tc od td mid tail : Bool) :
    let d0 := xor (xor oc mid) (xor od mid)
    let d1 := xor (xor tc tail) (xor td tail)
    xor d0 d1 = xor (xor od tc) (xor oc td) := by
  cases oc <;> cases tc <;> cases od <;> cases td <;> cases mid <;> cases tail <;> decide

abbrev W := Bool × Bool × Bool × Bool
abbrev Six := Bool × Bool × Bool × Bool × Bool × Bool

def eval6 (w : W) : Six :=
  let (x,y,z,t) := w
  ((!x) && (!y),(!z) && (!t),x && z,x && t,y && z,y && t)

def choice : W := (false,true,false,true)
def code (a : Bool) : Six := (false,false,false,false,false,a)

/-- The directions are 100110, 011101, 000011, in coordinate order. -/
abbrev passes (a : Bool) (w : W) :=
  let (v1,v2,v3,v4,v5,v6) := eval6 w
  xor v1 (xor v4 v5)=false ∧ xor v2 (xor v3 (xor v4 (xor v6 a)))=false ∧
  xor v5 (xor v6 a)=false

theorem three (a : Bool) (w : W) : passes a w ↔ eval6 w = code a := by
  rcases w with ⟨x,y,z,t⟩
  cases a <;> cases x <;> cases y <;> cases z <;> cases t <;> decide

theorem single (a : Bool) (w : W) : eval6 w = code a ↔ a=true ∧ w=choice := by
  rcases w with ⟨x,y,z,t⟩
  cases a <;> cases x <;> cases y <;> cases z <;> cases t <;> decide

theorem readout (tag : Six → Label I) (inj : ∀ a b, tag a=tag b → a=b)
    (c d : Node I) (a : Bool) (w : W) :
    common (middle tag c (code a)) (middle tag d (eval6 w)) ↔ passes a w := by
  rw [meet_iff tag inj,three,eq_comm]

/- No uniqueness assumption on the source verifier. -/
variable {X Y : Type}

def ready (V : X → Y → Bool) (q : X) (z : Y) := ∃ w, passes (V q z) w

theorem per_candidate (V : X → Y → Bool) (q : X) (z : Y) : ready V q z ↔ V q z=true := by
  constructor
  · rintro ⟨w,e⟩;exact ((single _ _).mp ((three _ _).mp e)).1
  · intro h;exact ⟨choice,(three _ _).mpr ((single _ _).mpr ⟨h,rfl⟩)⟩

theorem unique_aux (V : X → Y → Bool) (q : X) (z : Y) (accepts : V q z=true) :
    ∃! w, passes (V q z) w := by
  refine ⟨choice,(three _ _).mpr ((single _ _).mpr ⟨accepts,rfl⟩),?_⟩
  exact fun w hw => ((single _ _).mp ((three _ _).mp hw)).2

theorem unique_iff (V : X → Y → Bool) (q : X) :
    (∃! zw : Y × W, passes (V q zw.1) zw.2) ↔ ∃! z, V q z=true := by
  constructor
  · rintro ⟨⟨z,w⟩,e,only⟩
    refine ⟨z,(per_candidate V q z).mp ⟨w,e⟩,?_⟩
    intro y hy
    obtain ⟨t,ht⟩ := (per_candidate V q y).mpr hy
    exact congrArg Prod.fst (only (y,t) ht)
  · rintro ⟨z,e,only⟩
    refine ⟨(z,choice),(three _ _).mpr ((single _ _).mpr ⟨e,rfl⟩),?_⟩
    rintro ⟨a,w⟩ hw
    obtain ⟨ha,hb⟩ := (single _ _).mp ((three _ _).mp hw)
    exact Prod.ext (only a ha) hb

theorem caseIV (V : X → Y → Bool) (f : X → Y) (q : X) :
    ((∃ z, ready V q z) ∧ ¬ready V q (f q)) ↔
    ∃ z, V q z=true ∧ V q (f q)=false := by
  simp only [per_candidate]
  cases h : V q (f q) <;> simp

/-- Signed integer cancellation on the eight actual truth bits. -/
def bit (b : Bool) : Int := if b then 1 else 0

def signed (live : Bool) : Int :=
  let u := bit live
  (1+u+u+1) - (u+u+u+1)

theorem odd (a : Bool) : signed a = 1 - bit a := by cases a <;> decide

theorem gap (live hit : Bool) (sound : hit=true → live=true) :
    signed hit - signed live = bit (live && !hit) := by
  cases live <;> cases hit <;> first | decide | exact (Bool.false_ne_true (sound rfl)).elim

end MeetResidual
#check MeetResidual.meet_iff
#check MeetResidual.readout
#check MeetResidual.unique_iff
#check MeetResidual.caseIV
#check MeetResidual.gap
#print axioms MeetResidual.meet_iff
#print axioms MeetResidual.crossing
#print axioms MeetResidual.corrections
#print axioms MeetResidual.three
#print axioms MeetResidual.single
#print axioms MeetResidual.readout
#print axioms MeetResidual.unique_aux
#print axioms MeetResidual.unique_iff
#print axioms MeetResidual.caseIV
#print axioms MeetResidual.gap
