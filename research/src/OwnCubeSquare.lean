import OwnCubeLock
import OwnCubeSignal
import CubeKGate

/-! Two actual calls, two actual rows. With fixed addresses and the
same native test, the four panels are diagonal or off-diagonal
according only to whether the row belongs to the code being tested.
The public projection has the same non-unit word on both codes. -/
namespace CoastlineQ.Own.Cube
open Complexity
open KnotRoundTrip.Next Feedback.Native
open FinalWeave.Cube FinalWeave.Kernel
open Weave.OddCube Weave.Cauchy
open PNP.Replay
open Port
open scoped Classical
noncomputable section

variable {E : ℕ} (b : Board E) (e : Corner ↪ Slot E) {y : W} {R a d : W → W}
def cornerCode (c : W) (j : Corner) :=
  if j = origin then c else (b.codes (e j)).encode
def cornerTest (x : W) (j : Corner) :=
  if j = origin then x else b.row (e j)
def square (c x : W) : Panel := fun i j =>
  decide (demand b.page (cornerCode b e c i) (cornerTest b e x j))

theorem cross_eq {c w x : W} (eq : ∀ z, demand b.page c z ↔ demand b.page w z) :
    square b e c x=square b e w x := by
  funext i j
  simp only [square,cornerCode]
  by_cases u : i = origin
  · simp only [ite_eq_left u,propext (eq _)]
  simp only [ite_eq_right u]

theorem stay : square b e (b.codes (e origin)).encode (b.row (e origin))=Fold.stored b e := by
  funext i j
  have c : cornerCode b e (b.codes (e origin)).encode i=(b.codes (e i)).encode := by
    rw [cornerCode];split
    · next h => rw [h]
    rfl
  have x : cornerTest b e (b.row (e origin)) j=b.row (e j) := by
    rw [cornerTest];split
    · next h => rw [h]
    rfl
  rw [square,c,x,Fold.stored]

theorem base_old : square b e b.base (b.row (e origin))=Fold.frozen b e origin := by
  funext i j
  have x : cornerTest b e (b.row (e origin)) j=b.row (e j) := by
    rw [cornerTest];split
    · next h => rw [h]
    rfl
  rw [square,x];rfl

theorem base_new (side : Middle b y) (audit : Crossing.contest R) :
    square b e b.base y=Fold.stored b e := by
  rw [←Fold.fresh b e origin side audit]
  funext i j
  rw [square,Fold.output,Fold.measured b e origin side audit];rfl

theorem alt (side : Middle b y) :
    square b e (b.codes (e origin)).encode y=Fold.frozen b e origin := by
  funext i j
  have c : cornerCode b e (b.codes (e origin)).encode i=(b.codes (e i)).encode := by
    rw [cornerCode];split
    · next h => rw [h]
    rfl
  apply Bool.eq_iff_iff.mpr
  rw [square,c,decide_eq_true_iff,cell,Fold.replaced b e origin side.base,cornerTest]
  by_cases z : j = origin
  · subst j
    exact iff_of_true (Ne.symm (side.outside _)) (by by_cases h : i = origin <;> simp [h])
  rw [ite_eq_right z,ne_eq,b.distinct.eq_iff,e.injective.eq_iff]
  constructor
  · exact fun h => .inr (Ne.symm h)
  intro h
  exact h.elim (fun a m => z (m.trans a)) Ne.symm

structure Exchange (y : W) (l r : W) : Prop where
  left : Fault b.page l (b.row (e origin))
  right : Fault b.page r y
  ll : square b e l (b.row (e origin))=Fold.stored b e
  rr : square b e r y=Fold.stored b e
  lr : square b e l y=Fold.frozen b e origin
  rl : square b e r (b.row (e origin))=Fold.frozen b e origin
  one : SecondExchange.total K15Code.f (Fold.stored b e)=1
  other : SecondExchange.total K15Code.f (Fold.frozen b e origin)≠1

theorem exchange (side : Middle b y) (audit : Crossing.contest R)
    {l r : W} (left : Fault b.page l (b.row (e origin))) (right : Fault b.page r y) :
    Exchange b e y l r := by
  have a := left.same (main_row b _) b.valid
  have c := right.same side.extra b.valid
  exact ⟨left,right,(cross_eq b e a).trans (stay b e),
    (cross_eq b e c).trans (base_new b e side audit),(cross_eq b e a).trans (alt b e side),
    (cross_eq b e c).trans (base_old b e),Fold.initial b e,Fold.loses b e origin side.base⟩

open Saturation.Drop in
theorem public_word {q : Polynomial ℕ} (h : Contract q) {p c z : W}
    (x : Fault p c z) : folded q p c=normal true ∧ output (folded q p c)=0xd93 := by
  have fail : ¬Crossing.Full p c := fun all =>
    (x.2.2 z x.2.1).mpr rfl (all.2 z x.2.1)
  rw [cellwise h,decide_eq_true fail]
  exact ⟨rfl,words.2⟩

end
end CoastlineQ.Own.Cube
#print axioms CoastlineQ.Own.Cube.exchange
#print axioms CoastlineQ.Own.Cube.public_word
