import CarryMotion

/-! Every word deformation below keeps every real point in the
high part of the exceptional fiber of A and simultaneously in B.
The extra coordinate is a genuinely printed auxiliary variable. -/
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
open Spot.Ordered (Pair finish)
open Spot.Ordered.Screen (walk planar slide bypass rise)
variable {w : W} {s : Bool} {l k : B2.Diagram}

def tiny (w : W) (ε : ℝ) (p : Pair) :=
  active w p ∧ p.1 (extra w)∈Set.Icc 0 ε ∧ p.2 (extra w)=0

theorem lift_bound (h : 8≤w.length) {ε : ℝ} (u : 0<ε) (v : ε≤1)
    (e : finish s l=finish s k) :
    slide (tiny w ε) (strand w s l) (strand w s k) := by
  let i := y w
  let j := extra w
  let f := walk w i s l
  let g := walk w i s k
  let H := bypass j ε f g
  obtain ⟨Y,J,D⟩ := axes h
  have p : ∀ t, planar w i (f t) := Spot.Ordered.Screen.all_planar Y _ _
  have q : ∀ t, planar w i (g t) := Spot.Ordered.Screen.all_planar Y _ _
  have l0 : f 0=g 0 := (Spot.Ordered.Screen.ends _ _ _ _).1.trans
    (Spot.Ordered.Screen.ends w i s k).1.symm
  have l1 : f 1=g 1 := (Spot.Ordered.Screen.ends _ _ _ _).2.trans
    ((congrArg (Spot.Ordered.pairAt) e).trans (Spot.Ordered.Screen.ends w i s k).2.symm)
  obtain ⟨a0,a1,b0,b1⟩ := Spot.Ordered.Screen.sides J D ε p q l0 l1
  have lc : Continuous H := Spot.Ordered.Screen.bypass_c _ _
    (Spot.Ordered.Screen.walk_cont _ _ _ _) (Spot.Ordered.Screen.walk_cont _ _ _ _)
  refine ⟨lift w ∘ H,(lift_c w).comp lc,fun t => congrArg (lift w) (a0 t),
    fun t => congrArg (lift w) (a1 t),fun t => congrArg (lift w) (b0 t),
    fun t => congrArg (lift w) (b1 t),?_⟩
  rintro ⟨r,t⟩
  let m := H (r,t)
  have hi : (lift w m).1 j=rise ε r t := by
    change put w m.1 (extra w)=_
    rw [(measured w m.1).2.2.2.2];simp [m,H,bypass,Spot.Ordered.Screen.adjust,j]
  have lo : (lift w m).2 j=0 := by
    change put w m.2 (extra w)=_
    rw [(measured w m.2).2.2.2.2]
    change Spot.Ordered.Screen.blend r ((f t).2 j) ((g t).2 j)=0
    rw [(Spot.Ordered.Screen.low_at (p t) J D).2,(Spot.Ordered.Screen.low_at (q t) J D).2,
      Spot.Ordered.Screen.blend_same]
  have R := Spot.Ordered.Screen.rise_range u r t
  have first : block w m.1 :=
    Spot.Ordered.Screen.adjust_ok J ⟨R.1,R.2.trans v⟩
      (Spot.Ordered.Screen.mix_ok r (p t).1 (q t).1)
  have last : block w m.2 := Spot.Ordered.Screen.mix_ok r (p t).2.1 (q t).2.1
  change tiny w ε (lift w m)
  refine ⟨in_box h first last ?_,hi.symm ▸ R,lo⟩
  intro collision
  have b := Spot.Ordered.Screen.rise_boundary u
    (hi.symm.trans ((congrFun collision j).trans lo))
  change (lift w (bypass j ε f g (r,t))).1=(lift w (bypass j ε f g (r,t))).2 at collision
  rcases b with b|b|b|b
  · subst r;rw [a0] at collision;exact (valid h s l t).1.2.2.2 collision
  · subst r;rw [a1] at collision;exact (valid h s k t).1.2.2.2 collision
  · subst t;rw [b0] at collision;exact (valid h s l 0).1.2.2.2 collision
  subst t;rw [b1] at collision;exact (valid h s l 1).1.2.2.2 collision

theorem whole (h : 8≤w.length) :
    slide (active w) (strand w s l) (strand w s k) ↔ B2.exp l%2=B2.exp k%2 := by
  constructor
  · intro t
    have v := (Spot.Ordered.Screen.matching t).2
    rw [(ends _ _ _).2,(ends _ _ _).2] at v
    exact Spot.Ordered.Screen.parity.mp (position_inj w v)
  intro t
  exact Spot.Ordered.Screen.restrict
    (lift_bound (s:=s) (l:=l) (k:=k) h zero_lt_one le_rfl (Spot.Ordered.Screen.parity.mpr t))
    (fun _ u => u.1)

end
end KnotRoundTrip.Next.Coherence.High
