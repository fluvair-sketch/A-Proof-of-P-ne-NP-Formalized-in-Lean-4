import CirclesDatum

/-! One globally continuous complex detector for each label. When
X and Y are both positive all equality coordinates are pinned.
On every other branch a radial correction puts the entire loop
in the slit plane, without creating a zero at any point. -/
namespace KnotRoundTrip.Next.Overall.Circles
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Chambers (vertex width)
open Chambers.Geo (Space cube draw unit corner)
open Thread (candidate Built Public)
open Shores (span payload)
open Plain (price sound discarded)
open Flags (co corner_of)
open Expand (emit inside join core challenge)
open Fold (trigger L datum target localAt)
open Fold.Leaf (canonical publicBoard ending)
open unitInterval
open scoped Classical ContinuousMap
noncomputable section
variable {z x y w v : W} {a b : TotalAssignment} {i j m n : ℕ} {d : Bool} {p q : Space}
open Fold (cross)
open Spot.Ordered.Screen (xy xy_c advance angular adv_scale adv_const adv_slit)

def agrees (s : Label m) (p : Space) :=
  ∀ j : Fin m, p (pos m j)=(if s j then (1:ℝ) else 0)
def weight (s : Label m) (p : Space) : ℝ :=
  ∏ j : Fin m, if s j then p (pos m j) else 1-p (pos m j)
def probe (s : Label m) (p : Space) : ℂ :=
  let f := localAt (panel m true) p
  xy (1-f 2-f 1+2*(1-weight s p)*min (f 2) (f 1)) (f 2-f 1)
def whole (m : ℕ) := cube (Expand.form true (panel m true))
def focus (m : ℕ) := Fold.chamber true (panel m true)

theorem continuous_weight (s : Label m) : Continuous (weight s) := by
  apply continuous_finset_prod
  intro j _
  by_cases q : s j=true
  · simp only [ite_eq_left q];exact continuous_apply _
  simp only [ite_eq_right q];exact continuous_const.sub (continuous_apply _)
theorem continuous_probe (s : Label m) : Continuous (probe s) := by
  have u := continuous_weight s
  unfold probe localAt
  apply xy_c <;> fun_prop

theorem own {s : Label m} (h : agrees s p) : weight s p=1 := by
  refine Finset.prod_eq_one fun j _ => ?_
  rw [h];cases s j <;> simp
theorem other {s : Label m} (h : p∈whole m) (c : cross (panel m true) p)
    (e : ¬agrees s p) : weight s p=0 := by
  unfold agrees at e
  push Not at e
  obtain ⟨j,r⟩ := e
  apply Finset.prod_eq_zero (Finset.mem_univ j)
  rcases pinned h c j with t|t <;> cases v : s j <;> simp [t,v] at r ⊢

theorem ray {s : Label m} (t : weight s p=1) :
    probe s p=Square.ray (localAt (panel m true) p) := by simp [probe,t,Square.ray]

theorem apart {s : Label m} (t : weight s p=0) :
    probe s p∈Complex.slitPlane := by
  simp only [Complex.mem_slitPlane_iff,probe,Spot.Ordered.Screen.xy_re,
    Spot.Ordered.Screen.xy_im,t]
  by_cases u : localAt (panel m true) p 2=localAt (panel m true) p 1
  · left;rw [u,min_self];ring_nf;norm_num
  exact .inr (sub_ne_zero.mpr u)

theorem never (s : Label m) (h : p∈whole m) : probe s p≠0 := by
  by_cases c : cross (panel m true) p
  · by_cases t : agrees s p
    · rw [ray (own t)];exact Fold.absent h
    exact Complex.slitPlane_ne_zero (apart (other h c t))
  have r : min (localAt (panel m true) p 2) (localAt (panel m true) p 1)=0 := by
    have v : 0≤localAt (panel m true) p 2 := (h.1 _).1
    have u : 0≤localAt (panel m true) p 1 := (h.1 _).1
    unfold Fold.cross at c
    by_cases e : localAt (panel m true) p 2=0
    · rw [e,min_eq_left u]
    have f := not_not.mp (fun a => c ⟨e,a⟩)
    rw [f,min_eq_right v]
  have a : probe s p=Square.ray (localAt (panel m true) p) := by simp [probe,Square.ray,r]
  rw [a];exact Fold.absent h
end
end KnotRoundTrip.Next.Overall.Circles
