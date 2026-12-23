import ScreenBlend

/-! An explicit endpoint-preserving deformation. A small positive
coordinate on the first strand makes the interior collision-free.
The closed square boundary uses the actual input trajectories.
No choice of over/under data is assumed to be a computation law. -/
namespace KnotRoundTrip.Next.Spot.Ordered.Screen
open Complexity Complexity.SAT BarrierRoundTrip
open Elevator.Middle (W)
open Chambers (width zero)
open Chambers.Geo (Space cube draw)
open unitInterval
open scoped Classical
noncomputable section

variable {w : W} {i j : ℕ} {ε : ℝ} {f g : I → Pair}

def thin (w : W) (j : ℕ) (ε : ℝ) (p : Pair) :=
  validAt w p ∧ p.1 j∈Set.Icc 0 ε ∧ p.2 j=0

def bypass (j : ℕ) (ε : ℝ) (f g : I → Pair) (x : I × I) : Pair :=
  (adjust j (rise ε x.1 x.2) (mix x.1 (f x.2).1 (g x.2).1),
    mix x.1 (f x.2).2 (g x.2).2)

theorem bypass_c (j : ℕ) (ε : ℝ) (cf : Continuous f) (cg : Continuous g) :
    Continuous (bypass j ε f g) :=
  (adjust_c j (rise_c _) (mix_c continuous_fst (cf.fst.comp continuous_snd)
    (cg.fst.comp continuous_snd))).prodMk
    (mix_c continuous_fst (cf.snd.comp continuous_snd) (cg.snd.comp continuous_snd))

theorem low_at {p : Pair} (a : planar w i p) (h : axis w j) (e : i≠j) :
    p.1 j=0 ∧ p.2 j=0 := by
  have r {q : Space} (v : flatAt i q) : q j=0 :=
    ((congrFun v j).symm.trans (sheet_zero h.1 e _ _))
  exact ⟨r a.2.2.1,r a.2.2.2.1⟩

theorem adjust_id {p : Space} (h : p j=0) : adjust j 0 p=p := by
  rw [adjust,←h,Function.update_eq_self]

theorem sides (h : axis w j) (e : i≠j) (ε : ℝ)
    (p : ∀ t, planar w i (f t)) (q : ∀ t, planar w i (g t))
    (x : f 0=g 0) (y : f 1=g 1) :
    (∀ t, bypass j ε f g (0,t)=f t) ∧ (∀ t, bypass j ε f g (1,t)=g t) ∧
    (∀ s, bypass j ε f g (s,0)=f 0) ∧ (∀ s, bypass j ε f g (s,1)=f 1) := by
  refine ⟨fun t => ?_,fun t => ?_,fun s => ?_,fun s => ?_⟩
  · simp [bypass,rise,adjust_id (low_at (p t) h e).1]
  · simp [bypass,rise,adjust_id (low_at (q t) h e).1]
  · simp [bypass,rise,←x,adjust_id (low_at (p 0) h e).1]
  simp [bypass,rise,←y,adjust_id (low_at (p 1) h e).1]

theorem detour (h : axis w j) (e : i≠j) (a : 0 < ε) (b : ε≤1)
    (cf : Continuous f) (cg : Continuous g)
    (p : ∀ t, planar w i (f t)) (q : ∀ t, planar w i (g t))
    (x : f 0=g 0) (y : f 1=g 1) : slide (thin w j ε) f g := by
  obtain ⟨l,r,m,n⟩ := sides h e ε p q x y
  refine ⟨_,bypass_c j ε cf cg,l,r,m,n,?_⟩
  rintro ⟨s,t⟩
  have hi : (bypass j ε f g (s,t)).1 j=rise ε s t := by simp [bypass,adjust]
  have lo : (bypass j ε f g (s,t)).2 j=0 := by
    change blend s ((f t).2 j) ((g t).2 j)=0
    rw [(low_at (p t) h e).2,(low_at (q t) h e).2,blend_same]
  have z := rise_range a s t
  refine ⟨⟨inside (adjust_ok h ⟨z.1,z.2.trans b⟩ (mix_ok s (p t).1 (q t).1)),
    inside (mix_ok s (p t).2.1 (q t).2.1),?_⟩,hi.symm ▸ z,lo⟩
  intro col
  have edge := rise_boundary a (hi.symm.trans ((congrFun col j).trans lo))
  rcases edge with d|d|d|d
  · subst s;rw [l] at col;exact separate (p t).2.2.2.2 col
  · subst s;rw [r] at col;exact separate (q t).2.2.2.2 col
  · subst t;rw [m] at col;exact separate (p 0).2.2.2.2 col
  subst t;rw [n] at col;exact separate (p 1).2.2.2.2 col

theorem escape (u : axis w i) (h : axis w j) (e : i≠j) (a : 0 < ε) (b : ε≤1)
    (s : Bool) (l k : B2.Diagram) :
    slide (thin w j ε) (walk w i s l) (walk w i s k) ↔ finish s l=finish s k := by
  constructor
  · intro p
    have t := (matching p).2
    rw [(ends _ _ _ _).2,(ends _ _ _ _).2] at t
    exact endpoints_inj t
  intro d
  refine detour h e a b (walk_cont _ _ _ _) (walk_cont _ _ _ _) (all_planar u s l)
    (all_planar u s k) ?_ ?_
  · rw [(ends _ _ _ _).1,(ends _ _ _ _).1]
  rw [(ends _ _ _ _).2,(ends _ _ _ _).2,d]

end
end KnotRoundTrip.Next.Spot.Ordered.Screen
