import ICouple
import GResidual
import LFinal

/-! The same paid address and the same formula throughout. There
are two logically different bits: global incompatibility and the
response of the external uniform gate. The latter cannot be erased
from the test for an actual erroneous refusal. -/
namespace KnotRoundTrip.Next.Floor
open Complexity Complexity.SAT BarrierRoundTrip
open LivePairs LiveFork EqualReturn
open Thread (Built candidate Public)
open Register (Gate)
open Plain (price sound discarded)
open Guard (start)
open Ports (Bits)
open scoped Classical
noncomputable section
attribute [local irreducible] print
variable {x : Bits} {g : Bits → Bits} {D : Gate}

def refused (D : Gate) (x : Bits) :=
  D (print x) (start (print x))=true
def missed (g : Bits → Bits) (D : Gate) (x : Bits) :=
  start (print x)∈TwistWord.surplus (print x) (g (print x)) D

theorem offered (h : ThreeSAT.Witness x []) :
    candidate (print x) (start (print x)) ∧ Sign.normal (print x) (start (print x)) := by
  have t := Shape.accepted (blank h)
  exact ⟨t,t,.inr (by rw [show (start (print x)).length=Shores.span (print x) from t.1,
    start,Shape.decoded])⟩

theorem exact (b : ∀ y, Built y (g y)) (h : ThreeSAT.Witness x []) :
    missed g D x ↔ Switch.collision (pair x) ∧ refused D x := by
  let y := print x
  have offer := offered h
  have within := ((b y).2.1 _).mpr offer.1.1
  have link : Stars.live (g y) (start y) ↔ Switch.collision (pair x) := by
    rw [(b y).2.2 _ within,best h,not_not]
  constructor
  · intro m
    obtain ⟨a,l⟩ := Finset.mem_filter.mp m
    exact ⟨link.mp l,(Finset.mem_filter.mp a).2.2.2⟩
  rintro ⟨s,r⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Thread.allowed.mpr offer.1.1,
    Guard.distinct y,offer.2,r⟩,link.mpr s⟩

theorem required (b : ∀ y, Built y (g y)) (s : ∀ y, sound y (g y) (D y))
    (h : ThreeSAT.Witness x []) (e : ¬Switch.collision (pair x)) : refused D x :=
  Plain.says_no (b _) ((Thread.missing (b _) _).mpr ((best h).mpr e)) _ (s _)

structure Witnessed (g : Bits → Bits) (D : Gate) (x : Bits) : Prop where
  yes : ThreeSAT.Witness (print x) []
  forced : ∀ i, Forced (ask x i) i
  shape : Physical (ask x false) (ask x true)
  view : exposed 2 (ask x false)=exposed 2 (ask x true)
  play : Switch.collision (pair x)
  wrong : missed g D x
  discardedStart : start (print x)∈discarded (print x) (g (print x)) (D (print x))
  cost : 3≤price (print x) (g (print x)) (D (print x))
  joint : 16≤JointLink.linked JointLink.Y (print x) (g (print x)) (D (print x))
  breadth : 6≤JointLink.span (print x) (g (print x)) (D (print x)) 0
  knot : ∀ j, JointLink.travel JointLink.x0 JointLink.y0 j (print x) (g (print x)) (D (print x))≠1
  five : ∀ i, TwistWord.gain (print x) (g (print x)) D i≠0

theorem priced (b : ∀ y, Built y (g y)) (s : ∀ y, sound y (g y) (D y))
    (h : ThreeSAT.Witness x []) :
    Witnessed g D x ↔ Switch.collision (pair x) ∧ refused D x := by
  refine ⟨fun v => (exact b h).mp v.wrong,?_⟩
  intro p
  let y := print x
  have ok := (ThreeSAT.mem_language_iff_witness y).mpr ⟨[],blank h⟩
  have hit := (exact b h).mpr p
  obtain ⟨f,u,e⟩ := opposed h p.1
  obtain ⟨a,hole,_⟩ := Thread.unique (b y)
  have bad := (TwistWord.separate (b y) (s y) ok hole).2.2 hit
  have enough := Finset.card_pos.mpr
    (show (discarded y (g y) (D y)).Nonempty from ⟨_,bad⟩)
  have high : 3≤price y (g y) (D y) := by rw [Plain.amount (b y)];omega
  refine ⟨blank h,f,u,e,p.1,hit,bad,high,?_,?_,fun j =>
      (JointLink.three (b y) (s y) j).1.mpr high,?_⟩
  · have a := (JointLink.connection (b y) (s y) JointLink.Y).1
    change JointLink.linked JointLink.Y y (g y) (D y)=(((price y (g y) (D y):ℤ)-1)*(-2))^2 at a
    change 16≤JointLink.linked JointLink.Y y (g y) (D y)
    rw [a]
    have z : (3:ℤ)≤price y (g y) (D y) := by exact_mod_cast high
    nlinarith
  · have z := (JointLink.three (b y) (s y) 0).2.1
    change 6≤JointLink.span y (g y) (D y) 0
    omega
  intro i
  have r := (TwistWord.exact (b y) (s y) ok i).2.2.2.2.2.2
  exact mt r.mp (Finset.nonempty_iff_ne_empty.mp ⟨_,hit⟩)

end
end KnotRoundTrip.Next.Floor
