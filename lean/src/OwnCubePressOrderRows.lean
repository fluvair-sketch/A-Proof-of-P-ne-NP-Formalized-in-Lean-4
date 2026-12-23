import OwnCubePressBound
import OwnSweepMath

/-! No clock table is provided to the runtime reader. Relabel the
chosen group by sorting its actual equal-length public comparison words in
the order of the distinct physical events. This is a mathematical
choice of a group. It preserves both signature collisions and
all original short replies and separating tests. -/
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

open Bundle (Record Process)
open Port (Board)
variable {E j l n : ℕ} {m : Machines} {q : Process m} {A : TM j}
    {B : Board E} {p z : Bits} {F : Bits → Bits} {T : Finset Bits}
    {s : Supply} {P : Pairs p n} {f : Slot E → Input n} {b : Fin (4*E) → Fin n}

theorem line_up (t v : Slot E → ℕ) (it : Function.Injective t) (iv : Function.Injective v) :
    ∃ e : Equiv.Perm (Slot E), ∀ i j, v (e i)≤v (e j) ↔ t i≤t j := by
  let S := Finset.univ.image t
  let T := Finset.univ.image v
  have left : S.card=2^E := by
    rw [show S=Finset.univ.image t from rfl,Finset.card_image_of_injective _ it,
      Finset.card_univ,Fintype.card_fin]
  have right : T.card=2^E := by
    rw [show T=Finset.univ.image v from rfl,Finset.card_image_of_injective _ iv,
      Finset.card_univ,Fintype.card_fin]
  let h := (S.orderIsoOfFin left).symm.trans (T.orderIsoOfFin right)
  let val (i : Slot E) : S := ⟨t i,Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have lift (i) : ∃ k, v k=(h (val i)).val := by
    obtain ⟨k,_,eq⟩ := Finset.mem_image.mp (h (val i)).property
    exact ⟨k,eq⟩
  choose e eq using lift
  have inj : Function.Injective e := by
    intro i j same
    have he : h (val i)=h (val j) := Subtype.ext
      ((eq i).symm.trans ((congrArg v same).trans (eq j)))
    exact it (congrArg Subtype.val (h.injective he))
  refine ⟨Equiv.ofBijective e (Finite.injective_iff_bijective.mp inj),
    fun i j => ?_⟩
  change v (e i)≤v (e j) ↔ _
  rw [eq,eq]
  exact h.le_iff_le

def stamp (x : Input n) := Nat.fromBits (check x)

theorem stamp_inj : Function.Injective (stamp (n:=n)) := by
  intro x y same
  have eq : check x=check y := Nat.fromBits_inj_of_length_eq
    ((IndexSAT.len x).trans (IndexSAT.len y).symm) same
  have left (w : Input n) (i : Fin n) : Assignment.get (check w++[]) i.val=w i :=
    at_left w (fun j => !(w j)) i []
  funext i
  rw [←left x i,eq,left]

def Sorted (r : Record q A l B) (f : Slot E → Input n) :=
  ∀ i j, stamp (f i)≤stamp (f j) ↔ r.clock i≤r.clock j

theorem order_rows (r : Record q A l B) (sel : Refund.Selected s P F T z f b) :
    ∃ e : Equiv.Perm (Slot E), Sorted r (f ∘ e) ∧ Refund.Selected s P F T z (f ∘ e) b := by
  have g := sel.matching
  obtain ⟨c,all⟩ := g.one
  obtain ⟨e,sort⟩ := line_up r.clock (stamp ∘ f) r.injective
    (stamp_inj.comp g.distinct)
  refine ⟨e,sort,⟨⟨g.distinct.comp e.injective,⟨c,fun _ => all _⟩,fun _ _ => g.same _ _,
    fun _ => g.live _,fun i j ne => g.separate (e i) (e j) (fun h => ne (e.injective h))⟩,
    fun _ _ => sel.guard _ _,?_⟩⟩
  exact sel.reads.comp e.injective

end
end CoastlineQ.Own.Cube.OriginCut.Press
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.line_up
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.stamp_inj
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.order_rows
