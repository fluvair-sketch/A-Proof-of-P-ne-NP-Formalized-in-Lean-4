import CarryPoints

/-! Physical winding comparison inside the high layer of both
presentations on the very same Marked board. -/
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
open Spot.Ordered.Screen (walk seen diff xy planar slide angular advance)
variable {w : W} {s : Bool} {l k : B2.Diagram}

def active (w : W) (q : Pair) :=
  (∀ d, q.1∈after d (Z w) 0 ∧ q.2∈after d (Z w) 0) ∧
  q.1 2=1 ∧ q.2 2=1 ∧ q.1≠q.2
def delta (w : W) (p : Pair) :=
  xy (p.2 (b w)-p.1 (b w)) (p.1 (y w)-p.2 (y w))
def clear (w : W) (q : Pair) := active w q ∧ delta w q≠0
def strand (w : W) (s : Bool) (l : B2.Diagram) :=
  lift w ∘ walk w (y w) s l

theorem axes (h : 8≤w.length) : axis w (y w) ∧ axis w (extra w) ∧ y w≠extra w :=
  ⟨Spot.Ordered.Screen.used_axis w (i:=2) (by omega),
   Spot.Ordered.Screen.used_axis w (i:=3) (by omega),(distinct_sites _).2.2.2.2.2⟩

theorem delta_c (w) : Continuous (delta w) :=
  Spot.Ordered.Screen.xy_c
    (((continuous_apply _).comp continuous_snd).sub ((continuous_apply _).comp continuous_fst))
    (((continuous_apply _).comp continuous_fst).sub ((continuous_apply _).comp continuous_snd))

theorem pushed (w : W) (q : Pair) : delta w (lift w q)=diff (y w) q := by
  simp only [delta,lift,diff,(measured w _).2.2.1,(measured w _).2.2.2.1]

theorem ends (w s l) :
    strand w s l 0=positions w s ∧ strand w s l 1=positions w (finish s l) := by
  simp only [strand,Function.comp_apply,(Spot.Ordered.Screen.ends _ _ _ _).1,
    (Spot.Ordered.Screen.ends _ _ _ _).2,lift_at,and_self]

theorem strands (w s l) : Continuous (strand w s l) :=
  (lift_c _).comp (Spot.Ordered.Screen.walk_cont _ _ _ _)

theorem in_box (h : 8≤w.length) {p : Pair} (r : block w p.1) (t : block w p.2)
    (e : (lift w p).1≠(lift w p).2) : active w (lift w p) :=
  ⟨fun d => ⟨(stays_high h r d).1,(stays_high h t d).1⟩,(measured w p.1).1,(measured w p.2).1,e⟩

theorem distinct {q : Pair} (u : delta w q≠0) : q.1≠q.2 := by
  intro t
  apply u
  simp [delta,t,xy]

theorem lifted (h : 8≤w.length) {p : Pair} (q : planar w (y w) p) : clear w (lift w p) := by
  have a : delta w (lift w p)≠0 := (pushed _ _).trans_ne
    (Spot.Ordered.Screen.distinct.mpr q.2.2.2.2)
  exact ⟨in_box h q.1 q.2.1 (distinct a),a⟩

theorem valid (h : 8≤w.length) (s l t) : clear w (strand w s l t) :=
  lifted h (Spot.Ordered.Screen.all_planar (axes h).1 _ _ _)

theorem rotation (h : 8≤w.length) (s l) :
    advance (delta w ∘ strand w s l) (angular (B2.exp l)) := by
  have same : delta w ∘ strand w s l = diff (y w) ∘ walk w (y w) s l := funext fun _ => pushed _ _
  rw [same];exact Spot.Ordered.Screen.count (axes h).1 _ _

theorem screen (h : 8≤w.length) :
    slide (clear w) (strand w s l) (strand w s k) ↔ B2.exp l=B2.exp k := by
  constructor
  · rintro ⟨H,c,a,r,t,v,u⟩
    let F := delta w ∘ H
    have m : (fun b => F (0,b))=delta w ∘ strand w s l := by funext z;simp [F,a]
    have n : (fun b => F (1,b))=delta w ∘ strand w s k := by funext z;simp [F,r]
    have q : advance (fun b => F (1,b)) (angular (B2.exp l)) :=
      Spot.Ordered.Screen.adv_fixed F ((delta_c _).comp c) (fun x => (u x).2)
        (fun _ => by simp [F,t]) (fun _ => by simp [F,v]) (by rw [m];exact rotation h _ _)
    rw [n] at q
    exact Spot.Ordered.Screen.angular_inj (Spot.Ordered.Screen.adv_unique q (rotation h _ _))
  intro e
  obtain ⟨H,c,a,r,t,v,u⟩ := Spot.Ordered.Screen.sufficient (s:=s) (axes h).1 e
  exact ⟨lift w ∘ H,(lift_c _).comp c,fun i => congrArg _ (a i),fun i => congrArg _ (r i),
    fun i => congrArg _ (t i),fun i => congrArg _ (v i),fun x => lifted h (u x)⟩

end
end KnotRoundTrip.Next.Coherence.High
