import CapBox

/-! One uniform section over every real prefix and S. The same
projected point also admits a section in the original winding
model by retaining X=Y=Z=0. -/
namespace KnotRoundTrip.Next.Overall.Cap
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Chambers (vertex width)
open Chambers.Geo (Space cube draw unit corner)
open Thread (candidate Built Public)
open Shores (span payload)
open Plain (price sound discarded)
open Flags (co corner_of)
open Expand (inside join core challenge pins links)
open unitInterval
open scoped Classical ContinuousMap
noncomputable section
variable {z x y w v : W} {a b : TotalAssignment} {i j n : ℕ} {d r : Bool} {p q : Space}
open Chambers.Geo (line between along pick round)
open Fold (display)
open Seam (travel)
variable {U V : Set ℕ} {A : Set Space} {φ : CNF}

open Fold (L)
theorem active (h : p∈box z) (c : corner (roof d z p) a) :
    ∃ b, Chambers.trim (L z) b=a ∧ legal z b ∧ inside z b 0=d ∧
      inside z b 1=false ∧ inside z b 2=false ∧
      ∀ i, 4 ≤ i → inside z b i=true := by
  let b : TotalAssignment := fun i => if i<L z then a i else true
  have l := Fold.room z
  have k (i) (t : i<L z) : b i=a i := ite_eq_left t
  refine ⟨b,?_,?_,?_,?_,?_,?_⟩
  · funext i;rw [Chambers.trim];split
    · exact k _ (by assumption)
    rename_i v
    exact ((c i).1 (by rw [roof];split_ifs <;> first | rfl | omega)).symm
  · intro i u
    rw [k i (by omega)]
    have e := c i
    rw [roof,ite_eq_left u] at e
    cases t : a i
    · exact (h.2.2 i u).1.resolve_right fun y => Bool.false_ne_true (t.symm.trans (e.2 y))
    exact (h.2.2 i u).2.resolve_right fun y => Bool.false_ne_true ((e.1 y).symm.trans t)
  · rw [Fold.first,k _ (by omega)]
    have e : roof d z p (N z)=draw (goal d z) (N z) := by simp [roof]
    exact (Chambers.Geo.agree c _ e).trans (ite_eq_left rfl)
  · rw [Fold.later,k _ (by omega)]
    exact (c _).1 (by rw [roof];split_ifs <;> first | rfl | omega)
  · rw [Fold.later,k _ (by omega)]
    exact (c _).1 (by rw [roof];split_ifs <;> first | rfl | omega)
  intro i u
  rw [Fold.later]
  by_cases v : i+N z<L z
  · rw [k _ v]
    exact (c _).2 (by rw [roof];split_ifs <;> first | rfl | omega)
  exact ite_eq_right v

theorem raised (h : p∈box z) (d : Bool) : roof d z p∈cube (form d z) := by
  refine ⟨roof_unit h.1 d z,fun a c => ?_⟩
  obtain ⟨b,f,k,u,v,w,t⟩ := active h c
  rw [←f,←bound d z]
  apply Chambers.full
  exact (meaning _ _ _).mpr ⟨k,⟨fun _ => u,fun g => (Bool.false_ne_true (v.symm.trans g)).elim,
    .inr (t _ le_rfl),Expand.one_tail (Expand.typed z) (le_max_left _ _) w
      (fun _ l => t _ ((show 4≤Expand.start (challenge z) from
        le_trans (by decide : 4≤6) (le_max_left _ _)).trans l))⟩,
    fun g => (Bool.false_ne_true (w.symm.trans g)).elim⟩
theorem old_raised (h : p∈box z) (d : Bool) : roof false z p∈cube (Expand.form d z) := by
  refine ⟨roof_unit h.1 false z,fun a c => ?_⟩
  obtain ⟨b,f,k,u,v,w,t⟩ := active h c
  rw [←f,←Fold.aligned d z]
  apply Chambers.full
  exact (Expand.iff_solution _ _ _).mpr ⟨k,⟨by simp [Square.rule,u,v,w],
    fun g => (Bool.false_ne_true (v.symm.trans g)).elim,
    .inr (t _ le_rfl),Expand.one_tail (Expand.typed z) (le_max_left _ _) w
      (fun _ l => t _ ((show 4≤Expand.start (challenge z) from
        le_trans (by decide : 4≤6) (le_max_left _ _)).trans l))⟩,
    fun g => (Bool.false_ne_true (w.symm.trans g)).elim⟩

theorem image (d : Bool) (z : W) :
    display z '' cube (form d z)=box z ∧ display z '' cube (Expand.form d z)=box z := by
  constructor
  · ext q
    exact ⟨by rintro ⟨_,t,rfl⟩;exact inside_box t,
      fun t => ⟨_,raised t d,projected t _⟩⟩
  ext q
  exact ⟨by rintro ⟨_,t,rfl⟩;exact old_box t,
    fun t => ⟨_,old_raised t d,projected t _⟩⟩
end
end KnotRoundTrip.Next.Overall.Cap
