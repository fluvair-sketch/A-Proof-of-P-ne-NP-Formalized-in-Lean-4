import FoldQuick
import FoldReview
import FoldWarm
import CTop

/-! The gate that updates its decision and the gate that keeps the
old refusal are both reliable on every board. On this explicit family
they differ by exactly one real refusal iff the cut bit is true.
The signed and reflected readings are distinguished throughout. -/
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

namespace Row
variable {m : ℕ}

variable {g : W → W}
theorem appended {D E : W → Bool} (b : Built x y)
    (p : price x y D=1) : discarded x y (fun a => D a || E a)=discarded x y E := by
  have safe := (Plain.cheapest b _).mp p
  apply Finset.ext
  intro a
  simp only [discarded,Finset.mem_filter,Bool.or_eq_true_iff]
  constructor
  · rintro ⟨t,v,h⟩
    exact ⟨t,v.resolve_left (fun u => Bool.false_ne_true ((safe a t h).symm.trans u)),h⟩
  rintro ⟨t,v,h⟩
  exact ⟨t,.inr v,h⟩

theorem first_loss (w : W) (a : W) :
    a∈discarded x y (fun u => decide (u=w)) ↔ a=w ∧ w∈Thread.ports x ∧ Stars.live y w := by
  simp only [discarded,Finset.mem_filter,decide_eq_true_iff]
  constructor
  · rintro ⟨t,rfl,h⟩;exact ⟨rfl,t,h⟩
  rintro ⟨rfl,t,h⟩;exact ⟨t,rfl,h⟩

theorem one (b : ∀ y, Built y (g y)) (z : W) (d : Bool)
    (q : trigger z ↔ d=true) (l : price (emit true z) (g (emit true z)) (review z)=1) :
    discarded (emit true z) (g (emit true z)) (delay z)=if d then {anchor z} else ∅ := by
  have it := appended (E:=Fold.initial z) (b _) l
  have r : anchor z∈Thread.ports (emit true z) := Thread.allowed.mpr (valid_both true z).1
  have h : Stars.live (g (emit true z)) (anchor z) ↔ d=true := (active b).trans q
  refine Eq.trans it ?_
  apply Finset.ext
  intro a
  refine Iff.trans (first_loss (x:=emit true z) (y:=g (emit true z)) (anchor z) a) ?_
  rw [and_iff_right r,h]
  cases d <;> simp

theorem only (b : ∀ y, Built y (g y)) (m : ℕ) (d : Bool) :
    let z := panel m d
    let x := emit true z
    discarded x (g x) (delay z)=if d then {anchor z} else ∅ :=
  one b _ _ (trigger_iff m d) (current b (exact_peak m d)).2.1

theorem paid (b : ∀ y, Built y (g y)) (m : ℕ) (d : Bool) :
    let z := panel m d
    let x := emit true z
    exactAt g false Fold.initial z ∧ exactAt g true review z ∧
    sound x (g x) (delay z) ∧
    price x (g x) (delay z)=(if d then 3 else 1) ∧
    Top.signed x (g x) (delay z)=0 ∧
    Top.loop x (g x) (review z)=0 ∧
    Top.loop x (g x) (delay z)=(if d then 2 else 0) ∧
    (B2.coloured (Top.loop x (g x) (delay z)+1) ↔ d=true) := by
  let z := panel m d
  let x := emit true z
  have u := current b (exact_peak m d)
  have s := safe_delay b z
  have t := Top.pair (b x) s
  have q : price x (g x) (delay z)=(if d then 3 else 1) := by
    rw [Plain.amount (b x),only b m d];cases d <;> simp
  have r : Top.loop x (g x) (review z)=0 := by
    rw [(Top.pair (b x) u.1).2.1]
    have e : price x (g x) (review z)=1 := u.2.1
    rw [Plain.amount (b x)] at e
    have zero : (discarded x (g x) (review z)).card=0 := by omega
    rw [zero];rfl
  have p : Top.loop x (g x) (delay z)=(if d then 2 else 0) := by
    rw [t.2.1,only b m d];cases d <;> simp
  refine ⟨previous b _,u,s,q,t.1,r,p,?_⟩
  rw [p,B2.fox_test];cases d <;> decide

theorem changed (m : ℕ) (d : Bool) :
    let z := panel m d
    (review z (anchor z)≠Fold.initial z (anchor z) ↔ d=true) ∧
    (z∈solved ↔ ∃! q, winding z q) ∧
    (ThreeSAT.Witness (emit true z) (payload (anchor z))) := by
  let z := panel m d
  have h : Fold.initial z (anchor z)=true := decide_eq_true rfl
  have k : review z (anchor z)=true ↔ ¬improves z := answer _
  refine ⟨?_,(complete m d).trans (disputed m d).2.1.symm,?_⟩
  · rw [h,Ne,k,not_not];exact complete m d
  have f : clean z := stable m d
  rw [anchor,ite_eq_left f];exact (fixed f true).2
end Row
end
end KnotRoundTrip.Next.Overall.Fold
