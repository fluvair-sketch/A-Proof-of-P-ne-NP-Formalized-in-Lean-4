import FoldSheet

/-! The loop lives on the actual coordinates N, N+1, N+2.
The first traveler's winding is already nontrivial on the cold
board, so even invisible detours of either traveler cannot contract
the lap. The relative two-strand measurement has the same value. -/
namespace KnotRoundTrip.Next.Overall.Fold
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Expand (emit form inside join valid)
open Chambers (vertex width)
open Chambers.Geo (Space cube draw unit corner)
open Thread (candidate Built Public)
open Shores (span payload)
open Register (Gate exactSecond)
open Plain (price sound discarded)
open Flags (co corner_of)
open unitInterval
open scoped Classical ContinuousMap
noncomputable section
variable {z x y w v : W} {a b : TotalAssignment} {i j : ℕ} {d : Bool} {p q : Space}
open Flags (clamp)
open Spot.Ordered.Screen (advance angular xy xy_c slide)
open Square (Pair)

open Spot.Ordered.Screen (angular_inj adv_unique adv_const)
def value (z : W) (v : Pair) := Square.ray (localAt z v.1)
def separation (z : W) (v : Pair) :=
  Square.separation (localAt z v.1,localAt z v.2)
def lap (z : W) (a b : TotalAssignment) (d f g : Bool) :=
  transport z a ∘ (Square.lap z b d f g : I → Pair)
theorem lap_c (z : W) (a b : TotalAssignment) (d f g : Bool) :
    Continuous (lap z a b d f g) :=
  (transport_c z a).comp (_root_.Path.continuous _)
theorem c_value (z : W) : Continuous (value z) :=
  Square.ray_c.comp ((c_local z).comp continuous_fst)

theorem absent (t : p∈cube (form true z)) : Square.ray (localAt z p)≠0 := by
  rw [Square.ray,Ne,Complex.ext_iff,Spot.Ordered.Screen.xy_re,Spot.Ordered.Screen.xy_im,
    Complex.zero_re,Complex.zero_im]
  intro e
  rcases border t with l|l|l|l <;> linarith
theorem same_angle (z : W) (a : TotalAssignment) (v : Pair) :
    value z (transport z a v)=Square.pointer v ∧
    separation z (transport z a v)=Square.separation v := by
  refine ⟨same_projection _ _ _,?_⟩
  simp only [separation,Square.separation,transport,coords _ _ _ (by decide : 2<3),
    coords _ _ _ (by decide : 1<3)]
theorem avoids {v : Pair} (z : W) (a : TotalAssignment) (h : Square.separation v≠0) :
    mold z a v.1≠mold z a v.2 := by
  intro e
  have k := (same_angle z a v).2
  rw [←k,separation,transport,e,Square.separation] at h
  exact h (by simp [xy])

theorem operates (u : datum z a) (h : clean z) (r : Square.plant z b)
    (d f g : Bool) (t : I) : pairAt d z (lap z a b d f g t) :=
  carries u h (Square.running r d f g t).1 (avoids _ _ (Square.running r d f g t).2.1)
theorem closed (z : W) (a b : TotalAssignment) (d f g : Bool) :
    lap z a b d f g 0=lap z a b d f g 1 := by
  simp only [lap,Function.comp_apply,_root_.Path.source,_root_.Path.target]
theorem angle (z : W) (a b : TotalAssignment) (d f g : Bool) :
    advance (value z ∘ lap z a b d f g) (angular (Square.exponent f g)) ∧
    advance (separation z ∘ lap z a b d f g) (angular (Square.exponent f g)) := by
  have v : value z ∘ lap z a b d f g=Square.pointer ∘ Square.lap z b d f g :=
    funext fun _ => (same_angle _ _ _).1
  have p : separation z ∘ lap z a b d f g=Square.separation ∘ Square.lap z b d f g :=
    funext fun _ => (same_angle _ _ _).2
  rw [v,p]
  exact ⟨Square.cost _ _ _ _ _ _ (fun _ _ => (Square.relation _ _ _ _ _).1),
    Square.cost _ _ _ _ _ _ (fun _ _ => (Square.relation _ _ _ _ _).2.1)⟩

theorem blocked (z : W) (a b : TotalAssignment) (p : Pair) :
    ¬slide (fun v : Pair => v.1∈cube (form true z))
      (lap z a b true true false) (fun _ => p) := by
  intro h
  have u := Square.transfer (value z) (c_value z) (fun _ t => absent t) h
    (angle z a b true true false).1
  have t : value z p≠0 := by
    obtain ⟨_,_,_,e,_,_,p⟩ := h
    exact absent (z:=z) (by simpa [e] using p (1,0))
  have k : advance (fun _ : I => value z p) (angular 0) := by
    rw [show angular 0=0 from by simp [angular]];exact adv_const t
  exact (by decide : Square.exponent true false ≠ 0) (angular_inj (adv_unique u k))
theorem survives (z : W) (a b : TotalAssignment) (p : Pair) :
    ¬slide (pairAt true z) (lap z a b true true false) (fun _ => p) := by
  rintro ⟨H,c,l,r,e,f,w⟩
  exact blocked z a b p ⟨H,c,l,r,e,f,fun x => (w x).1.1⟩
end
end KnotRoundTrip.Next.Overall.Fold
