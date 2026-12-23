import FoldWinding

/-! Essential winding is a property of this very same observed fiber.
A loop lying in any other fiber has a principal logarithm, so no
nonzero winding about the missing center can occur there. -/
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

open Spot.Ordered.Screen (adv_slit adv_unique angular_inj)
def winding (z : W) (y : Space) := ∃ f : I → Space, Continuous f ∧
  (∀ t, f t∈fiber true z y) ∧ f 0=f 1 ∧
  advance (fun t => Square.ray (localAt z (f t))) (angular 2)

theorem slit (_h : p∈cube (form true z)) (n : ¬cross z p) :
    Square.ray (localAt z p)∈Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff,Square.ray,Spot.Ordered.Screen.xy_re,
    Spot.Ordered.Screen.xy_im]
  by_cases e : localAt z p 2-localAt z p 1=0
  · left
    have t : localAt z p 2=0 ∨ localAt z p 1=0 := by unfold cross at n;tauto
    rcases t with t|t <;> linarith
  exact .inr e

theorem locate (h : winding z q) : trigger z ∧ q=target z := by
  obtain ⟨f,c,v,l,m⟩ := h
  by_contra e
  have k (t : I) : ¬cross z (f t) := by
    intro b
    obtain ⟨a,r⟩ := unique (v t).1 b
    exact e ⟨a,(v t).2.symm.trans r⟩
  have a : Continuous (fun t => Square.ray (localAt z (f t))) :=
    Square.ray_c.comp ((c_local z).comp c)
  have u := adv_slit a (fun t => slit (v t).1 (k t))
  have p := adv_unique m u
  simp only [l,sub_self] at p
  exact (by decide : (2:ℤ)≠0) (angular_inj (p.trans (by simp [angular])))

theorem create (h : trigger z) (v : Square.plant z b) : winding z (target z) := by
  obtain ⟨a,y⟩ := prepare h
  exact ⟨fun t => (lap z a b true true false t).1,
    continuous_fst.comp (lap_c z a b true true false),fun t => (operates y h.1 v true true false t).1,
    congrArg Prod.fst (closed z a b true true false), (angle z a b true true false).1⟩

theorem located (x : W) (q : Space) :
    winding (compress x) q ↔ trigger (compress x) ∧ q=target (compress x) := by
  refine ⟨locate,?_⟩
  rintro ⟨h,rfl⟩
  obtain ⟨_,p⟩ := Square.seed ((start x).mp h)
  exact create h p
theorem single (x : W) :
    (∃! q, winding (compress x) q) ↔ trigger (compress x) := by
  refine ⟨fun ⟨_,p,_⟩ => (locate p).1,fun h => ?_⟩
  exact ⟨_,(located _ _).mpr ⟨h,rfl⟩,fun _ p => (locate p).2⟩

theorem positive (w : W) :
    (∃! q, winding (compress (Overall.source w)) q) ↔ w∈SAT.language := by
  rw [single,hit,special]
theorem charge (x : W) :
    (∃! q, winding (compress x) q) ↔
      ¬Thread.best (emit true (compress x)) (anchor (compress x)) := by
  rw [single,cold,not_not]
end
end KnotRoundTrip.Next.Overall.Fold
