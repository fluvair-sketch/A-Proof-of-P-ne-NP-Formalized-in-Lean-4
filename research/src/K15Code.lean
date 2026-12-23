import LossRead

/-! # One fixed Cauchy readout, an actual regular instance and its cut

Use the coordinate order of Weave; the paper's increasing-order indices
are obtained by the change of basis below. The field element of exact-one
is 0x6eb in that order. The arithmetic characterization lets the same
incidence computation prove both the answer and the equality gadget.
-/
namespace K15Code
open Weave.OddCube Weave.Cauchy

def name (x y z : Bool) : Corner := (x,y,xor y z)

def f : Filling := fun v => v == name false false true || v == name false true false || v == name true false false

def hit (x y z : Bool) : BitVec 12 := half f (name x y z)

def read13b (t : BitVec 12) : Bool :=
  xor (t.getLsbD 0) (xor (t.getLsbD 1) (xor (t.getLsbD 3)
    (xor (t.getLsbD 4) (xor (t.getLsbD 5) (t.getLsbD 8)))))

def bit (b : Bool) : Int := if b then 1 else 0

theorem control : encode f=0x6eb := by decide

theorem exact (x y z : Bool) : read13b (hit x y z)=true ↔ bit x+bit y+bit z=1 := by
  cases x <;> cases y <;> cases z <;> decide

theorem cnf (x y z : Bool) : read13b (hit x y z)=true ↔
    (x || y || z) = true ∧ (x && y)=false ∧ (x && z)=false ∧ (y && z)=false := by
  rw [exact];cases x <;> cases y <;> cases z <;> decide

theorem bound (b : Bool) : 0 ≤ bit b ∧ bit b ≤ 1 := by cases b <;> decide

theorem bit_inj {a b : Bool} (h : bit a=bit b) : a=b := by
  cases a <;> cases b <;> simp_all [bit]

/-- For input literal values a,b,c, s and t select the second or third
literal only when it is the first true one. The slack bits are forced. -/
def gadget (a b c : Bool) (r : Bool × Bool × Bool × Bool × Bool) : Prop :=
  let (s,t,u,v,w) := r
  bit a + bit s + bit t=1 ∧ bit s + bit (!b) + bit u=1 ∧
  bit t + bit (!c) + bit v=1 ∧ bit t + bit b + bit w=1

def extend (a b c : Bool) :=
  let s := (!a) && b
  let t := (!a) && (!b)
  (s,t,b && !s,c && !t,(!t) && (!b))

theorem firstTrue (a b c : Bool) (r : Bool × Bool × Bool × Bool × Bool) :
    gadget a b c r ↔ (a || b || c)=true ∧ r = extend a b c := by
  rcases r with ⟨s,t,u,v,w⟩
  unfold gadget extend
  cases a <;> cases b <;> cases c <;> cases s <;> cases t <;>
    cases u <;> cases v <;> cases w <;> decide

theorem clause (a b c : Bool) : (∃! r, gadget a b c r) ↔ (a || b || c)=true := by
  constructor
  · rintro ⟨r,ok,_⟩;exact ((firstTrue _ _ _ _).mp ok).1
  · intro ok;exact ⟨extend a b c,(firstTrue _ _ _ _).mpr ⟨ok,rfl⟩,fun _ e => ((firstTrue _ _ _ _).mp e).2⟩
end K15Code
