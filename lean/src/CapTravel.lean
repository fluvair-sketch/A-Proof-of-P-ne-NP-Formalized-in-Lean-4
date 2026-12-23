import CapTail

/-! Coordinate sweeps give one continuous contraction to a section
over any prescribed set of observations. -/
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
abbrev Sample (d : Bool) (z : W) (A : Set Space) := ↥(region d z A)
def beginAt (d : Bool) (z : W) (A : Set Space) (n : ℕ) : Sample d z A → Space :=
  fun p => pin d z n p.val
def atStep (d : Bool) (z : W) (A : Set Space) (n : ℕ) : Sample d z A → Space :=
  fun p => flood d z n p.val
theorem c_begin (d : Bool) (z : W) (A : Set Space) (n : ℕ) : Continuous (beginAt d z A n) :=
  (continuous_paint _ _).comp continuous_subtype_val
theorem c_step (d : Bool) (z : W) (A : Set Space) (n : ℕ) : Continuous (atStep d z A n) :=
  (continuous_paint _ _).comp (c_begin _ _ _ 5)

theorem next_pin (z : W) (d : Bool) (n : ℕ) (h : i≠n+N z) (p : Space) :
    pin d z n p i=pin d z (n+1) p i := by
  have e : i∈front z n ↔ i∈front z (n+1) := by
    simp only [front,Set.mem_ofPred_eq];omega
  rw [pin,pin,paint,paint,e]
theorem next_tail (z : W) (d : Bool) (n : ℕ) (h : i≠n) (p : Space) :
    flood d z (n+1) p i=flood d z n p i := by
  have e : i∈tail z (n+1) ↔ i∈tail z n := by
    simp only [tail,Set.mem_ofPred_eq];omega
  rw [flood,flood,Function.comp_apply,Function.comp_apply,paint,paint,e]

theorem first_sweep (d : Bool) (z : W) (A : Set Space) (h : n≤5) :
    travel (region d z A) Subtype.val (beginAt d z A n) := by
  induction n with
  | zero =>
    exact ⟨fun u => u.2.val,continuous_subtype_val.comp continuous_snd,fun u => u.2.2,
      fun _ => rfl,fun p => (untouched z d p.val).symm⟩
  | succ n ih =>
    have t : n≤5 := by omega
    refine (ih t).trans (segment (j:=n+N z) (c_begin _ _ _ _) (c_begin _ _ _ _)
      (fun p => pin_in p.2 t) (fun p => pin_in p.2 h) ?_ (fun p _ k => next_pin z d n k p.1))
    intro p
    rw [beginAt,beginAt,pin,pin,retained (unseen _ _),retained (unseen _ _)]

theorem second_sweep (d : Bool) (z : W) (A : Set Space) (n : ℕ) :
    travel (region d z A) (atStep d z A n) (atStep d z A 0) := by
  induction n with
  | zero =>
    exact ⟨fun u => atStep d z A 0 u.2,(c_step _ _ _ _).comp continuous_snd,
      fun u => fluid u.2.2 _,fun _ => rfl,fun _ => rfl⟩
  | succ n ih =>
    have t := segment (d:=d) (z:=z) (A:=A) (j:=n) (c_step d z A (n+1)) (c_step d z A n)
      (fun p => fluid p.2 _) (fun p => fluid p.2 _)
      (fun p => (shown _ _ _ _).trans (shown _ _ _ _).symm)
      (fun p _ k => next_tail z d n k p.1)
    exact t.trans ih

theorem itinerary (d : Bool) (z : W) (A : Set Space) :
    travel (region d z A) Subtype.val (atStep d z A 0) := by
  have u : travel (region d z A) Subtype.val (atStep d z A (L z)) :=
    (first_sweep d z A le_rfl).finish fun p => (start p.1 d z).symm
  exact u.trans (second_sweep d z A _)
end
end KnotRoundTrip.Next.Overall.Cap
