import JPower

/-! One actual stack of five-strand words for each source.
A known fallback is included and then the public canonical filter
is applied. We price that derived public gate, explicitly. -/
namespace KnotRoundTrip.Next.TwistWord
open Complexity Complexity.SAT BarrierRoundTrip
open Thread (Public Built marks ports)
open Stars (W)
open Weave.OddCube (Corner)
open Register (origin)
open Jones.Laurent (L Coefficient ground)
open scoped Classical
noncomputable section
variable {x y : W} {d : Register.Gate}

def adjusted (d : Register.Gate) := Sign.lift (Guard.extra d)
def whole (x y : W) (d : Register.Gate) (i : Corner) := braid x y (Guard.extra d x) i
def index (x : W) (d : Register.Gate) := Sign.total x (Guard.extra d x)
def gain (x y : W) (d : Register.Gate) (i : Corner) :=
  Jones.Laurent.Stack.raw (Universal.value ground.model.mer (whole x y d i))

theorem public_adjustment (fp : Public d) : Public (adjusted d) := Sign.public_cut (Guard.public_extra fp)
theorem safety (b : Built x y) (ok : Plain.sound x y (d x)) :
    Plain.sound x y (adjusted d x) := Sign.safe b
  (fun u mem test => ok u mem (Bool.or_eq_false_iff.mp test).1)

theorem entry (b : Built x y) (d : Register.Gate) (i : Corner) :
    Brunnian.magnus 4 (whole x y d i)=index x d := score b _ _

theorem coefficient (b : Built x y) (d : Register.Gate) (i : Corner) :
    Coefficient (gain x y d i) (-48*(index x d)^2) := by
  rw [gain,whole,normal ground.model.mer b]
  exact (Jones.Laurent.Stack.power (index x d)).2

theorem collapse (b : Built x y) (d : Register.Gate) (i : Corner) :
    (gain x y d i=0 ↔ index x d=0) ∧
    (Brunnian.groupWord (whole x y d i)=1 ↔ index x d=0) := by
  refine ⟨?_,(empty b _ i).trans (Sign.drop _ _)⟩
  constructor
  · intro a
    have e := coefficient b d i
    rw [a] at e
    have z := Jones.Laurent.unique e Jones.Laurent.zero
    simpa using z
  intro e
  have t : Sign.total x (Guard.extra d x)=0 := e
  rw [gain,whole,normal ground.model.mer b,t,zpow_zero,Jones.Laurent.Stack.raw,
    Units.val_one,sub_self]

theorem paid (b : Built x y) (ok : Plain.sound x y (d x)) :
    2*index x d + (Plain.price x y (adjusted d x):ℤ)=3 := by
  have price := Cube.marked_count b (safety b ok)
  have on' : origin x∈marks x (Sign.cut x (Guard.extra d x)) := by
    exact Finset.mem_filter.mpr ⟨Thread.allowed.mpr List.length_replicate,
      Bool.and_eq_true_iff.mpr ⟨Guard.root _ _,decide_eq_true ⟨Thread.fallback x,.inl rfl⟩⟩⟩
  have e := Sign.balance x (Guard.extra d x)
  rw [ite_eq_left on'] at e
  change index x d + ((marks x (adjusted d x)).card:ℤ)=2 at e
  omega

theorem squared (b : Built x y) (ok : Plain.sound x y (d x)) (i : Corner) :
    Coefficient (gain x y d i) (-12*((Plain.price x y (adjusted d x):ℤ)-3)^2) ∧
    (gain x y d i=0 ↔ Plain.price x y (adjusted d x)=3) ∧
    (Brunnian.magnus 4 (whole x y d i)≤0 ↔ x∈ThreeSAT.language) := by
  have e := paid b ok
  have s : (Plain.price x y (adjusted d x):ℤ)-3= -2*index x d := by omega
  have ext : Plain.sound x y (Guard.extra d x) :=
    fun u m h => ok u m (Bool.or_eq_false_iff.mp h).1
  refine ⟨?_,(collapse b d i).1.trans (by omega),?_⟩
  · rw [s,show -12*(-2*index x d)^2= -48*(index x d)^2 by ring]
    exact coefficient b d i
  rw [entry b]
  exact Sign.encoded b ext

theorem measures (b : Built x y) (d : Register.Gate) (i : Corner) :
    (gain x y d i=0 ↔ Brunnian.groupWord (whole x y d i)=1) ∧
    (gain x y d i=0 ↔ Sign.Drops x (Guard.extra d x)) :=
  ⟨(collapse b _ _).1.trans (collapse b _ _).2.symm,
    (collapse b _ _).1.trans (Sign.drop _ _).symm⟩

end
end KnotRoundTrip.Next.TwistWord
