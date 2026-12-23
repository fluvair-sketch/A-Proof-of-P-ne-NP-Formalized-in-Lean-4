import CarryToll
import ScreenResult

/-! The actual pair of high assignments has a common solid face on
both presentations, including inside the exceptional A fiber. Its
switch coordinate stays exactly one, and its projected point zero.
This is not a passage from one component of A to the other. -/
namespace KnotRoundTrip.Next.Coherence.High
open Complexity Complexity.SAT BarrierRoundTrip
open Elevator.Middle (W)
open Spot (wire forget k15 cut spare)
open Spot.Ordered (code site sample after validAt)
open Spot.Ordered.Screen (axis block Z sheet)
open Chambers.Geo (Space draw)
open unitInterval
open scoped Classical
noncomputable section

variable {w : W} {p : Space}

theorem up (h : block w p) (g : p 2=1) (d : Bool) :
    p∈after d (Z w) 0 := by
  have v := Spot.Ordered.Screen.inside h
  cases d
  case true => exact v
  refine ⟨⟨h.1,fun a b => ?_⟩,v.2⟩
  have c := v.1.2 a b
  have l : Chambers.width (Spot.Ordered.print true (Z w))=
      Chambers.width (Spot.Ordered.print false (Z w)) :=
    congrArg (·+1) ((Spot.Ordered.len true _).trans (Spot.Ordered.len false _).symm)
  have r := (Spot.Ordered.eval _ _ _).mp c.2
  refine ⟨fun i n => c.1 i (l.trans_le n),(Spot.Ordered.eval _ _ _).mpr ?_⟩
  exact ⟨⟨r.1.1,r.1.2.trans ((b 2).2 g).symm⟩,r.2⟩

def a (w : W) := site (Z w) 0
def b (w : W) := site (Z w) 1
def y (w : W) := site (Z w) 2
def extra (w : W) := site (Z w) 3
def put (w : W) (p : Space) : Space := fun i =>
  if i=2 then 1 else if i=a w then 1-p 2 else if i=b w then p 2 else p i

theorem a_hi (w : W) : 3 < a w := Spot.Ordered.position _ _
theorem b_hi (w : W) : 3 < b w := Spot.Ordered.position _ _
theorem y_hi (w : W) : 3 < y w := Spot.Ordered.position _ _
theorem distinct_sites (w : W) : a w ≠ b w ∧ a w ≠ y w ∧ b w ≠ y w ∧
    a w ≠ extra w ∧ b w ≠ extra w ∧ y w ≠ extra w := by
  unfold a b y extra site;omega

theorem put_c (w) : Continuous (put w) := by
  refine continuous_pi fun i => ?_
  by_cases h : i=2
  · simp only [put,ite_eq_left h];exact continuous_const
  by_cases g : i=a w
  · simp only [put,ite_eq_right h,ite_eq_left g];exact continuous_const.sub (continuous_apply _)
  by_cases l : i=b w
  · simp only [put,ite_eq_right h,ite_eq_right g,ite_eq_left l];exact continuous_apply _
  simp only [put,ite_eq_right h,ite_eq_right g,ite_eq_right l];exact continuous_apply _

theorem measured (w : W) (p : Space) :
    put w p 2=1 ∧ put w p (a w)=1-p 2 ∧ put w p (b w)=p 2 ∧
    put w p (y w)=p (y w) ∧ put w p (extra w)=p (extra w) := by
  obtain ⟨h,l,r,m,n,c⟩ := distinct_sites w
  have := a_hi w
  have := b_hi w
  have := y_hi w
  have z : 3 < extra w := Spot.Ordered.position _ _
  simp only [put,ite_true,ite_eq_right (by omega : a w≠2),
    ite_eq_right (by omega : b w≠2),ite_eq_right (by omega : y w≠2),
    ite_eq_right (by omega : extra w≠2),ite_eq_right (Ne.symm h),
    ite_eq_right (Ne.symm l),ite_eq_right (Ne.symm r),
    ite_eq_right (Ne.symm m),ite_eq_right (Ne.symm n),and_self]

theorem put_block (l : 8≤w.length) (h : block w p) : block w (put w p) := by
  have m : a w < cut (Z w) := (Spot.Ordered.used (w:=w) (i:=0) (by omega)).2.1
  have n : b w < cut (Z w) := (Spot.Ordered.used (w:=w) (i:=1) (by omega)).2.1
  have r := a_hi w
  have u := b_hi w
  refine ⟨?_,?_,?_,?_,fun i q v => ?_⟩
  · intro i
    rw [put];split
    · exact ⟨zero_le_one,le_rfl⟩
    split
    · exact ⟨sub_nonneg.mpr (h.1 2).2,sub_le_self _ (h.1 2).1⟩
    split
    · exact h.1 2
    exact h.1 _
  · rw [put,ite_eq_right (by decide),ite_eq_right (by omega),ite_eq_right (by omega)]
    exact h.2.1
  · rw [put,ite_eq_right (by decide),ite_eq_right (by omega),ite_eq_right (by omega)]
    exact h.2.2.1
  · rw [put,ite_eq_right (by decide),ite_eq_right (by omega),ite_eq_right (by omega)]
    exact h.2.2.2.1
  rw [put,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]
  exact h.2.2.2.2 _ q v

theorem stays_high (l : 8≤w.length) (h : block w p) (d : Bool) :
    put w p∈after d (Z w) 0 ∧ put w p 2=1 :=
  ⟨up (put_block l h) (measured _ _).1 d,(measured _ _).1⟩

end
end KnotRoundTrip.Next.Coherence.High
