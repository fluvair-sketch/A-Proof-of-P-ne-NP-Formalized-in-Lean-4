import SpotDrop
import SpotWords

/-! Same observations and an FP-involutive code change, but all
geometric fibers in the second code admit a continuous path to
the same section point. The new path is explicit. -/
namespace KnotRoundTrip.Next.Spot
open Complexity Complexity.SAT BarrierRoundTrip
open Elevator.Middle
open Chambers.Geo (Space unit corner cube pick draw)
open scoped Classical
noncomputable section

def flat (z : W) (y : Space) := {p | p∈cube (plain z) ∧ proj z p=y}
def off (p : Space) : Space := Function.update p 2 0

variable {s : Bool} {z : W} {p q y : Space}
theorem off_switch (p : Space) : off p 2=0 := by simp [off]
theorem not_switch (p : Space) {i : ℕ} (h : i≠2) : off p i=p i :=
  Function.update_of_ne h _ _

theorem below (s : Bool) (u : p 2=0) : p∈flat z y ↔ p∈fiber s z y := by
  have h (a) (c : corner p a) :
      Chambers.vertex (plain z) a ↔ Chambers.vertex (form s z) a := by
    have e := swap_vertices s z a
    rw [fixed s ((c 2).1 u)] at e
    exact e
  exact and_congr (and_congr_right fun _ => forall_congr' fun a =>
    forall_congr' fun c => h a c) Iff.rfl

theorem muted (h : p∈flat z y) : off p∈flat z y := by
  refine ⟨⟨fun i => ?_,fun a c => ?_⟩,?_⟩
  · by_cases e : i=2
    · rw [e,off_switch];exact ⟨le_rfl,zero_le_one⟩
    rw [not_switch p e];exact h.1.1 _
  · let b := Function.update a 2 (pick p 2)
    have eq : mute b=a := by
      have t := (c 2).1 (off_switch p)
      funext i
      by_cases e : i=2
      · subst i;simp [mute,t]
      simp only [mute,b,Function.update_of_ne e]
    have cp : corner p b := by
      intro i
      by_cases e : i=2
      · subst i;simpa [b] using Chambers.Geo.round p 2
      have ok := c i
      rw [not_switch p e] at ok
      simpa only [b,Function.update_of_ne e] using ok
    exact eq ▸ mute_ok (h.1.2 b cp)
  rw [←h.2]
  funext i
  have t : i+cut z≠2 := by have := spacer z;omega
  simp only [proj,not_switch p t]

theorem flat_segment (u : p∈flat z y) (v : q∈flat z y) {j : ℕ}
    (h : ∀ i, i≠j → p i=q i) : JoinedIn (flat z y) p q := by
  refine ⟨Chambers.Geo.line _ _,fun t => ?_⟩
  obtain ⟨ok,d⟩ := Chambers.Geo.along u.1.1 v.1.1 t
  refine ⟨convex_edge u.1 v.1 h d ok,?_⟩
  have e := u.2.trans v.2.symm
  rw [←u.2]
  funext i
  by_cases m : i<n z
  · have b := congrFun e i
    simp only [proj,ite_eq_left m] at b ⊢
    exact d _ b
  simp only [proj,ite_eq_right m]

theorem clip_off (z : W) (p : Space) (k : ℕ) : clip z k (off p) 2=0 := by
  simp [clip,off_switch]
theorem section_off (z : W) (y : Space) : put z y 2=0 := ite_eq_left (spacer z)

theorem flat_clips (h : p∈flat z y) (k : ℕ) : clip z k (off p)∈flat z y :=
  (below false (clip_off z p k)).mpr
    (clips ((below false (off_switch p)).mp (muted h)) (off_switch p) k)

theorem route (h : p∈flat z y) : JoinedIn (flat z y) (put z y) p := by
  have v := (below false (off_switch p)).mp (muted h)
  have go (k : ℕ) : JoinedIn (flat z y) (put z y) (clip z k (off p)) := by
    induction k with
    | zero =>
      have m := flat_clips h 0
      rw [beginning v] at m ⊢
      exact JoinedIn.refl m
    | succ k ih =>
      apply ih.trans
      refine flat_segment (flat_clips h k) (flat_clips h (k+1)) (j:=k) ?_
      intro i t
      have e : keep z k i ↔ keep z (k+1) i :=
        or_congr (show i<k ↔ i<k+1 by omega) Iff.rfl
      by_cases m : keep z k i
      · rw [clip,clip,ite_eq_left m,ite_eq_left (e.mp m)]
      rw [clip,clip,ite_eq_right m,ite_eq_right (mt e.mpr m)]
  have t := go (Chambers.width (form false z))
  rw [end_at v] at t
  exact t.trans (flat_segment (muted h) h (j:=2) (fun i e => not_switch p e))

theorem trivial (h : y∈cube (expand z)) : IsPathConnected (flat z y) :=
  ⟨_,(below false (section_off z y)).mpr (home false h),fun _ v => route v⟩

theorem flat_onto (z : W) (y : Space) : (flat z y).Nonempty ↔ y∈cube (expand z) := by
  refine ⟨fun ⟨p,h⟩ => ?_,fun m => ⟨_,(below false (section_off z y)).mpr (home false m)⟩⟩
  exact (onto false z y).mp ⟨_,(below false (off_switch p)).mp (muted h)⟩

end
end KnotRoundTrip.Next.Spot
