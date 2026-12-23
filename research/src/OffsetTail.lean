import OffsetSingle
import SeamResult

/-! Two coordinates suffice for *all* prescribed homotopy types.
Here are the literal vertex and corner comparisons. No information
is replaced by an oracle test of the topology. -/
namespace KnotRoundTrip.Next.Offset
open Complexity Complexity.SAT
open Chambers.Geo (Space unit corner cube line along)
open Flags (clamp)
open unitInterval
open scoped Classical ContinuousMap
noncomputable section
variable {S T : Set Space} {r s p q x y z : Space} {i j : ℕ} {φ : CNF}
open BarrierRoundTrip
open Stars (W)
open Flags (Graph)
open Seam (formula post)
open Chambers (width vertex)
variable {P : Pins} {G : Graph} {u w : W} {d : Bool} {a b : TotalAssignment}

theorem width_eq (G : Graph) (u : W) (b d : Bool) :
    width (formula G b u)=width (formula G d u) :=
  congrArg (·+1) ((Seam.identical G b u).trans (Seam.identical G d u).symm)
theorem before_bit (G : Graph) (u : W) : 2<post G u :=
  (show 2<3 from by decide).trans (Seam.far G u).1
theorem inside_bit (G : Graph) (u : W) (d : Bool) : post G u<width (formula G d u) :=
  (Nat.lt_succ_self _).trans (Seam.room _ _ _)
theorem at_post {l : ℝ} (t : corner (set (post G u) p l) a) :
    ∃ b, corner p b ∧ ∀ j, j≠post G u → b j=a j := by
  let b := Function.update a (post G u) (Chambers.Geo.pick p (post G u))
  refine ⟨b,fun j => ?_,fun _ v => Function.update_of_ne v _ _⟩
  by_cases n : j=post G u
  · subst j
    simp only [b,Function.update_self]
    exact Chambers.Geo.round _ _
  have e := t j
  rw [there n] at e
  simpa only [b,Function.update_of_ne n] using e

theorem header (h : vertex (formula G d u) b)
    (k : ∀ j, j≠post G u → b j=a j) :
    (∀ m i, width (formula G m u)≤ i → a i=false) ∧
    CNF.evalTotal a (Flags.formula G true u)=true ∧
    (a 2=false → a (Seam.endAt G u)=true) := by
  obtain ⟨r,t⟩ := (Seam.logic _ _ _ _).mp h.2
  refine ⟨fun m i l => ?_,(Seam.previous (G:=G) (z:=u) (fun _ v => k _ v.ne)).mp r,?_⟩
  · rw [←k i ((inside_bit G u m).trans_le l).ne']
    exact h.1 i ((width_eq G u d m).trans_le l)
  intro e
  rw [←k (Seam.endAt G u) (Nat.succ_ne_self _)]
  exact (t.1 ((k _ (before_bit G u).ne).trans e)).2

theorem fill (h : p∈cube (formula G d u)) : set (post G u) p 1∈cube (formula G true u) := by
  refine ⟨put_unit _ h.1 ⟨zero_le_one,le_rfl⟩,fun a t => ?_⟩
  obtain ⟨b,c,f⟩ := at_post t
  obtain ⟨l,k,z⟩ := header (h.2 _ c) f
  have o := (t _).2 (here _ _ _)
  exact ⟨l _,(Seam.logic _ _ _ _).mpr ⟨k,fun e => ⟨o,z e⟩,
    fun _ b => (Bool.false_ne_true (b.symm.trans o)).elim⟩⟩

theorem bring_down (h : p∈cube (formula G true u)) (c : p 2≠1) :
    set (post G u) (set 2 p 0) 0∈cube (formula G false u) := by
  have v : set 2 p 0∈cube (formula G true u) := by
    refine face h (put_unit _ h.1 ⟨le_rfl,zero_le_one⟩) (fun j => ?_)
    by_cases e : j=2
    · subst j;rw [here];exact ⟨fun _ => rfl,fun t => (c t).elim⟩
    rw [there e];exact ⟨id,id⟩
  refine ⟨put_unit _ v.1 ⟨le_rfl,zero_le_one⟩,fun a t => ?_⟩
  obtain ⟨b,k,f⟩ := at_post t
  obtain ⟨l,q,z⟩ := header (v.2 _ k) f
  have w := (t _).1 (here _ _ _)
  have y : a 2=false := (t 2).1 (by rw [there (before_bit _ _).ne,here])
  exact ⟨l _,(Seam.logic _ _ _ _).mpr ⟨q,fun e => ⟨w,z e⟩,
    fun e => (Bool.false_ne_true (y.symm.trans e)).elim⟩⟩

theorem at_top (h : p∈cube (formula G true u)) (v : p 2=1) : p∈cube (formula G false u) := by
  refine ⟨h.1,fun a c => ?_⟩
  have q := h.2 a c
  have t := (Seam.logic _ _ _ _).mp q.2
  exact ⟨fun _ k => q.1 _ ((width_eq _ _ _ _).trans_le k),
    (Seam.logic _ _ _ _).mpr ⟨t.1,fun e => (Bool.false_ne_true (e.symm.trans ((c _).2 v))).elim,t.2.2⟩⟩
end
end KnotRoundTrip.Next.Offset
