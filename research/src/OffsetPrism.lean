import OffsetShear

/-! The warm space contains a vertical segment over every upper
solution. Shearing this segment gives all the missing intermediate
values of the two redundant switch coordinates. -/
namespace KnotRoundTrip.Next.Offset
open Complexity Complexity.SAT
open Chambers.Geo (Space unit corner cube line along)
open Flags (clamp)
open unitInterval
open scoped Classical ContinuousMap
noncomputable section
variable {S T : Set Space} {r s p q x y z : Space} {i j : ℕ} {φ : CNF}
open BarrierRoundTrip
open Spot (flat fiber form plain proj toggle idx)
open Chambers.Geo (draw)
open BarrierRoundTrip.Stars (W)
variable {u : W} {d : Bool} {a : TotalAssignment} {t : ℝ}

theorem lower (h : p∈fiber d u y) : shear d (-1) p∈flat u y := by
  let q := shear d (-1) p
  have f : q (idx d)=0 := by rw [show q=shear d (-1) p from rfl,copy,agrees h.1];ring
  refine ⟨⟨fun i => ?_,fun a c => ?_⟩,(observe _ _ _ _).trans h.2⟩
  · by_cases e : i=idx d
    · subst i;change 0≤q _ ∧ q _≤1;rw [f];exact ⟨le_rfl,zero_le_one⟩
    rw [shear,ite_eq_right e];exact h.1.1 _
  have t : corner p (toggle d a) := by
    intro i
    by_cases e : i=idx d
    · subst i
      have l := c 2
      rw [switchAt] at l
      rw [agrees h.1,toggle,ite_eq_left rfl,(c _).1 f,Bool.false_xor]
      exact l
    have b := c i
    rw [shear,ite_eq_right e] at b
    rw [toggle,ite_eq_right e]
    exact b
  have b := (Spot.swap_vertices _ _ _).mpr (h.1.2 _ t)
  rwa [Spot.invert] at b

theorem upper (d : Bool) (h : p∈flat u y) (v : p 2=0 ∨ p 2=1) :
    shear d 1 p∈fiber d u y := by
  have j : shear d 1 p (idx d)=p 2 := by rw [copy,zero_at h.1];ring
  refine ⟨⟨gentle ⟨zero_le_one,le_rfl⟩ h.1 d,fun a c => ?_⟩,(observe _ _ _ _).trans h.2⟩
  have m : a (idx d)=a 2 := by
    have q := c (idx d)
    have r := c 2
    rw [j] at q
    rw [switchAt] at r
    exact v.elim (fun t => (q.1 t).trans (r.1 t).symm) (fun t => (q.2 t).trans (r.2 t).symm)
  apply (Spot.swap_vertices _ _ _).mp
  apply h.1.2
  intro i
  by_cases e : i=idx d
  · subst i
    rw [toggle,ite_eq_left rfl,m,Bool.xor_self,zero_at h.1]
    simp
  have b := c i
  rw [shear,ite_eq_right e] at b
  rw [toggle,ite_eq_right e]
  exact b

theorem onto (d : Bool) (u : W) (y : Space) :
    shear d 1 '' {p∈flat u y | p 2=0 ∨ p 2=1}=fiber d u y := by
  ext p
  refine ⟨?_,fun h => ⟨_,⟨lower h,?_⟩,?_⟩⟩
  · rintro ⟨q,⟨t,k⟩,rfl⟩;exact upper _ t k
  · rw [switchAt];exact Spot.discrete h.1
  rw [compose_shear,add_neg_cancel,neutral];rfl

theorem raised (h : p∈flat u y) (t : p 2≠0) : set 2 p 1∈flat u y := by
  refine ⟨face h.1 (put_unit _ h.1.1 ⟨zero_le_one,le_rfl⟩) ?_,?_⟩
  · intro i
    by_cases e : i=2
    · subst i;rw [here];exact ⟨fun a => (t a).elim,fun _ => rfl⟩
    rw [there e];exact ⟨id,id⟩
  rw [←h.2]
  funext i
  have j := Spot.spacer u
  rw [proj,proj,there (by omega : i+Spot.cut u≠2)]

theorem prism (h : p∈flat u y) (d : Bool) :
    (∃ l∈fiber d u y, l 2=0 ∧ ∀ i, i≠idx d → i≠2 → l i=p i) ∧
    (p 2≠0 → ∃ q∈fiber d u y, q 2=1 ∧ ∀ i, i≠idx d → i≠2 → q i=p i) := by
  refine ⟨⟨_,upper d (Spot.muted h) (.inl (Spot.off_switch _)),?_,?_⟩,
    fun e => ⟨_,upper d (raised h e) (.inr (here _ _ _)),?_,?_⟩⟩
  · rw [switchAt,Spot.off_switch]
  · intro i v k;rw [shear,ite_eq_right v,Spot.not_switch _ k]
  · rw [switchAt,here]
  intro i v k;rw [shear,ite_eq_right v,there k]

theorem levels (h : p∈flat u y) (d : Bool) :
    (shear d 1 p∈fiber d u y ↔ p 2=0 ∨ p 2=1) ∧
    (p 2≠0 → y=0 ∧ Spot.on u) := by
  refine ⟨⟨fun v => ?_,upper d h⟩,fun e => ?_⟩
  · have a := Spot.discrete v.1
    rwa [switchAt] at a
  obtain ⟨q,g,b,_⟩ := (prism h d).2 e
  exact Spot.only g b
end
end KnotRoundTrip.Next.Offset
