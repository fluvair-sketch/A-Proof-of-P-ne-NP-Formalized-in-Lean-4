import ScreenPlane

/-! All stacked paths have an exact copy in the solid box, with
the same labeled endpoints. The horizontal and height projection
already distinguishes the two moving certificates. -/
namespace KnotRoundTrip.Next.Spot.Ordered.Screen
open Complexity Complexity.SAT BarrierRoundTrip
open Elevator.Middle (W)
open Chambers (width zero)
open Chambers.Geo (Space cube draw)
open unitInterval
open scoped Classical
noncomputable section

variable {w : W} {i j : ℕ}

def flatAt (i : ℕ) (p : Space) := sheet i (p 2) (p i)=p
def seen (i : ℕ) (p : Pair) := p.1 2≠p.2 2 ∨ p.1 i≠p.2 i
def projected (w : W) (i : ℕ) (p : Pair) := validAt w p ∧ seen i p
def planar (w : W) (i : ℕ) (p : Pair) :=
  block w p.1 ∧ block w p.2 ∧ flatAt i p.1 ∧ flatAt i p.2 ∧ seen i p

theorem sheet_flat (l : 3 < i) (x y : ℝ) : flatAt i (sheet i x y) := by
  rw [flatAt,sheet_switch,sheet_axis l]

theorem on_walk (w : W) (s : Bool) (l : B2.Diagram) (t : I) :
    walk w (spare (Z w)) s l t=follow w s l t := by
  change record w (spare (Z w)) (follow w s l t)=_
  induction l generalizing s t with
  | nil => exact stationary w _ _
  | cons b l ih =>
    change record w (spare (Z w)) (((leg w s b).trans (follow w (!s) l)) t)=
      ((leg w s b).trans (follow w (!s) l)) t
    rw [_root_.Path.trans_apply]
    split
    · rename_i h
      have p (q) : swapHeight w (spare (Z w)) (drawAt w q)=drawAt w q := by
        rw [original]
        exact sheet_flat (spare_axis w).1 _ _
      cases s <;> simp [leg,record,u,v,p]
    exact ih _ _

theorem all_planar (a : axis w i) (s : Bool) (l : B2.Diagram) (t : I) :
    planar w i (walk w i s l t) := by
  let j := spare (Z w)
  let q := follow w s l t
  have h : validAt w q := stays w s l t
  have r : record w j q=q := on_walk w s l t
  have m (p : Space) (x : p∈after true (Z w) 0) :
      block w (swapHeight w i p) := sheet_ok a (x.1.1 _) (x.1.1 _)
  change planar w i (record w i q)
  refine ⟨m _ h.1,m _ h.2.1,sheet_flat a.1 _ _,sheet_flat a.1 _ _,?_⟩
  by_contra d
  simp only [seen,record,swapHeight,sheet_switch,sheet_axis a.1,not_or,not_not] at d
  have e : (record w j q).1=(record w j q).2 := by
    simp only [record,swapHeight,d.1,d.2]
  rw [r] at e
  exact h.2.2 e

theorem separate {q : Pair} (v : seen i q) : q.1≠q.2 := by
  intro e;rcases v with h|h
  · exact h (congrFun e _)
  exact h (congrFun e _)

theorem apparent {q : Pair} (a : planar w i q) : projected w i q :=
  ⟨⟨inside a.1,inside a.2.1,separate a.2.2.2.2⟩,a.2.2.2.2⟩

theorem endpoints_ne (s : Bool) : (pairAt s).1≠(pairAt s).2 := by
  intro e;have t := congrFun e 2
  cases s
  · exact zero_ne_one (α:=ℝ) t
  exact one_ne_zero (α:=ℝ) t

theorem endpoints_inj : Function.Injective pairAt := by
  intro s t e
  cases s <;> cases t
  · rfl
  · exact (endpoints_ne false (congrArg Prod.fst e)).elim
  · exact (endpoints_ne true (congrArg Prod.fst e)).elim
  rfl

/-- Parameter 1 deforms the trajectory. Parameter 2 runs the trajectory.
Both labeled endpoints remain fixed. -/
def slide (allowed : Pair → Prop) (f g : I → Pair) :=
  ∃ H : I × I → Pair, Continuous H ∧
    (∀ t, H (0,t)=f t) ∧ (∀ t, H (1,t)=g t) ∧
    (∀ s, H (s,0)=f 0) ∧ (∀ s, H (s,1)=f 1) ∧
    ∀ x, allowed (H x)

theorem matching {A : Pair → Prop} {f g : I → Pair} (h : slide A f g) :
    f 0=g 0 ∧ f 1=g 1 := by
  obtain ⟨_,_,_,v,a,b,_⟩ := h
  exact ⟨(a 1).symm.trans (v 0),(b 1).symm.trans (v 1)⟩

end
end KnotRoundTrip.Next.Spot.Ordered.Screen
