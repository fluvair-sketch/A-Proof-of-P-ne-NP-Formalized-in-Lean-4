import ScreenExact
import ScreenPrecision
import PublicResult

/-! Direct junction with the ordered middle-board control. No change
of presentation, schedule, observer program, or cost is used when
varying the two height readings of a shared path. -/
namespace KnotRoundTrip.Next.Spot.Ordered.Screen
open Complexity Complexity.SAT BarrierRoundTrip
open Elevator.Middle (W)
open Chambers (width zero)
open Chambers.Geo (Space cube draw)
open unitInterval
open scoped Classical
noncomputable section

def prescribed (w : W) (i : ℕ) :=
  ∀ s l k, (slide (projected w i) (walk w i s l) (walk w i s k) ↔ B2.exp l=B2.exp k) ∧
    (slide (validAt w) (walk w i s l) (walk w i s k) ↔ B2.exp l%2=B2.exp k%2)

def compare (w : W) (i : ℕ) (l k : B2.Diagram) :=
  slide (validAt w) (walk w i false l) (walk w i false k) ∧
    ¬slide (seen i) (walk w i false l) (walk w i false k)

theorem exhibit {w : W} {i j : ℕ} (h : axis w i) (u : axis w j) (v : i≠j) :
    prescribed w i ∧ compare w i [true,true] [] ∧
    compare w i [true,true] [true,false] ∧
    compare w i [true,true,true] [true] ∧
    compare w i [true,true,true] [true,false,true] ∧
    compare w i [true,true,true] [false,false,false] ∧
    slide (projected w i) (walk w i false [true,false]) (walk w i false []) ∧
    ¬slide (validAt w) (walk w i false [true]) (walk w i false []) := by
  have f (l k) (a : B2.exp l≠B2.exp k) (b : B2.exp l%2=B2.exp k%2) :
      compare w i l k :=
    ⟨(loose h u v).1.mpr b,mt (tight h).2.2.mp a⟩
  exact ⟨fun _ _ _ => ⟨(tight h).2.1,(loose h u v).1⟩,
    f _ _ (by decide) (by decide),f _ _ (by decide) (by decide),
    f _ _ (by decide) (by decide),f _ _ (by decide) (by decide),
    f _ _ (by decide) (by decide),(tight h).2.1.mpr (by decide),
    mt (loose h u v).1.mp (by decide)⟩

/-- Even a nonlinear continuous complex detector of full configurations
that never vanishes has zero change of log on every displayed pure loop. -/
theorem all_pure {w : W} {i j : ℕ} (a : axis w i) (b : axis w j) (e : i≠j)
    {F : Pair → ℂ} (c : ContinuousOn F {p | validAt w p}) (nz : ∀ p, validAt w p → F p≠0)
    (s : Bool) (l : B2.Diagram) (p : B2.exp l%2=0) :
    advance (F ∘ walk w i s l) 0 := by
  have e0 : B2.exp []%2=B2.exp l%2 := by rw [p];rfl
  obtain ⟨H,C,L,R,A,B,h⟩ := (loose (s:=s) a b e).1.mpr e0
  have y : Continuous (F ∘ H) := c.comp_continuous C h
  have q : (fun t => (F ∘ H) (1,t))=F ∘ walk w i s l := by funext t;simp [R]
  have z : (fun t => (F ∘ H) (0,t))=fun _ => F (pairAt s) := by
    funext t
    rw [Function.comp_apply,L]
    exact congrArg F (stationary _ _ _)
  have f : validAt w (pairAt s) := by
    have t := leg_ok w s false 0
    rwa [_root_.Path.source] at t
  rw [←q]
  refine adv_fixed _ y (fun r => nz _ (h r)) ?_ ?_ ?_
  · intro r;simp [A]
  · intro r;simp [B]
  rw [z];exact adv_const (nz _ f)

theorem same_board :
    Positive.Lap.RunsOn family (reply crown) ∧ center crown∈FP ∧
    ∃ g∈FP, ∃ c∈FP, (∀ x, Thread.Built x (g x)) ∧ (∀ x, Positive.compiled x (c x)) ∧
    ∀ w : W, 8≤w.length →
      let z := Z w
      let i := site z 0
      let j := site z 1
      Data g c z true ∧ shrinks true z ∧ ¬shrinks false z ∧
      tensors z (reply crown) (reply crown) ∧
      (occurs (print true z) 2 ∧ occurs (print true z) i ∧ occurs (print true z) j) ∧
      prescribed w i ∧
      (∀ s E, (∃ p, realizes w s E p) ↔ common w E) ∧
      (∀ (F : Space → ℂ) (D : ℂ → Space), ContinuousOn F (after true z 0) →
        ∀ r, (∀ p∈after true z 0, close p (D (F p)) r) → (1:ℝ)/2≤r) ∧
      Set.InjOn (binary (width (print true z))) {p | p∈cube (print true z) ∧ boolean p} := by
  obtain ⟨_,_,run,m,g,u,c,v,x,y,h⟩ := single_board
  refine ⟨run,m,g,u,c,v,x,y,?_⟩
  intro w l
  obtain ⟨a,b,_,e,_,o⟩ := listed_axes (w:=w) (by omega)
  have t := two_returns w
  exact ⟨(h w l).1 _,t.2.2,t.2.1,(two_controls w l).2.1,o,(exhibit a b e).1,parity_only w,
    fun _ D H _ r => lower a b e H D r,(discrete _).2⟩

end
end KnotRoundTrip.Next.Spot.Ordered.Screen
