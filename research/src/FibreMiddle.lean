import FibreStretch
import FibreWrite

/-! The new values of the two split wires need not be the old
ones. Each former way of satisfying the middle clause remains
available on the entire segment, including at ties. -/
namespace KnotRoundTrip.Next.Shore.Apex.Single.Fibre
open Complexity Complexity.SAT BarrierRoundTrip
open Overall.Expand (family start)
open Overall.Cap (stamp paint continuous_paint lift_corner)
open TapeCuts (skip)
open Chambers (vertex trim)
open Chambers.Geo (Space cube corner line between draw pick round along agree)
open unitInterval
open scoped Classical ContinuousMap
noncomputable section
variable {b : Bool} {d : Slot} {a u v : TotalAssignment} {z w : Bits} {i j n : ℕ}
  {p q r : Space} {U V : Set ℕ} {φ : CNF}

variable {A B : TotalAssignment → Prop} {X : Type} [TopologicalSpace X] {F : X → Space}
open Seam (travel)

namespace Top
variable {x y w : Lit} {d e : Bool} {k : ℕ}

theorem mark (h : x.var+6<base z) {q : Space} (k : grade q x≠0) :
    fact z (fill z q) x := by
  unfold fact hits;rw [placed h]
  exact reliable k

theorem ready (g : Overall.clean z) (h : q∈direct (task z)) :
    fill z q∈full z peak := by
  refine character.mpr ⟨valid _ _,anchored_fill g _,fun i x y w k => ?_⟩
  obtain ⟨a,_,b⟩ := bounds k
  obtain ⟨u,v⟩ := table k q
  refine ⟨?_,?_,?_⟩
  · by_cases p : grade q x=0
    · exact .inr (by rw [u,p,sub_zero])
    exact .inl (mark a p)
  · rcases h.2 i x y w k with e|e|e
    · exact .inl (by rw [u,pinned e,sub_self])
    · obtain ⟨_,c,_⟩ := bounds k
      exact .inr (.inl (mark c (by rw [pinned e];exact one_ne_zero)))
    exact .inr (.inr (v.trans (pinned e)))
  by_cases p : grade q w=0
  · exact .inl (v.trans p)
  exact .inr (mark b p)

theorem retained (l : between (stretch z p) (fill z (read z p)) q)
    (v : x.var+6<base z) (g : grade (read z p) x≠0) : fact z q x := by
  have t := mark v g
  unfold fact hits at t ⊢
  have m : stretch z p (raw z x)=fill z (read z p) (raw z x) := by
    rw [before v,placed v];rfl
  exact (l _ m).trans (m.trans t)

theorem safe_move (h : p∈full z peak) (l : between (stretch z p) (fill z (read z p)) q) :
    conditions z q := by
  intro i x y w k
  obtain ⟨a,b,c⟩ := bounds k
  obtain ⟨f,g,t⟩ := (character.mp h).2.2 _ _ _ _ k
  obtain ⟨u,v⟩ := table k (read z p)
  obtain ⟨r,s⟩ := frozen z p i
  have hit (j : Lit) (z₀ : fact z p j) : grade (read z p) j=1 := pinned z₀
  have left (e : p (aux z i)=0) : q (aux z i)=0 := by
    have m := f.resolve_right (by rw [e];norm_num)
    rw [hit _ m,sub_self] at u
    exact (l _ ((r.trans e).trans u.symm)).trans (r.trans e)
  have right (e : p (aux z i+1)=1) : q (aux z i+1)=1 := by
    have m := t.resolve_left (by rw [e];norm_num)
    rw [hit _ m] at v
    exact (l _ ((s.trans e).trans v.symm)).trans (s.trans e)
  refine ⟨?_,?_,?_⟩
  · by_cases e : grade (read z p) x=0
    · have m := f.resolve_left (fun q => one_ne_zero ((hit _ q).symm.trans e))
      rw [e,sub_zero] at u
      exact .inr ((l _ ((r.trans m).trans u.symm)).trans (r.trans m))
    exact .inl (retained l a e)
  · rcases g with k|k|k
    · exact .inl (left k)
    · exact .inr (.inl (retained l b (by rw [hit _ k];exact one_ne_zero)))
    exact .inr (.inr (right k))
  by_cases e : grade (read z p) w=0
  · have m := t.resolve_right (fun q => one_ne_zero ((hit _ q).symm.trans e))
    rw [e] at v
    exact .inl ((l _ ((s.trans m).trans v.symm)).trans (s.trans m))
  exact .inr (retained l c e)

theorem legal (g : Overall.clean z) (h : p∈full z peak) (t : I) :
    line (stretch z p) (fill z (read z p)) t∈full z peak := by
  have y := safe h
  have k := ready g (projects h)
  obtain ⟨m,l⟩ := along y.1 k.1 t
  exact character.mpr ⟨m,anchored_between (character.mp y).2.1 (character.mp k).2.1 l,safe_move h l⟩

end Top

end
end KnotRoundTrip.Next.Shore.Apex.Single.Fibre
