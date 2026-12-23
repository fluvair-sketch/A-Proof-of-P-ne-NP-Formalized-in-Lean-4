import CapLoop

/-! Exactly one noncontractible fiber on the active winding board.
No other obstruction in a different fiber is left unclassified.
This property is intrinsic to the cubical spaces of this compiler. -/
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

open Fold (winding trigger target)
def exceptional (z : W) (q : Space) :=
  (Fold.fiber true z q).Nonempty ∧ ¬ContractibleSpace ↥(Fold.fiber true z q)

theorem change (h : p∈cube (Expand.form d z)) (k : ¬Fold.cross z p) (r : Bool) :
    p∈cube (Expand.form r z) := by
  refine ⟨h.1,fun a c => ?_⟩
  obtain ⟨f,l,t,w⟩ := (Fold.exactly _ _ _).mp (h.2 _ c)
  refine (Fold.exactly _ _ _).mpr ⟨f,l,⟨⟨t.1.1,?_⟩,t.2⟩,w⟩
  intro x y
  exact (k ⟨fun e => Bool.false_ne_true (((c _).1 e).symm.trans x),
    fun e => Bool.false_ne_true (((c _).1 e).symm.trans y)⟩).elim

theorem exclusion (h : p∈Fold.fiber d z q) (s : ¬(trigger z ∧ q=target z)) :
    ¬Fold.cross z p := by
  intro t
  have u := Fold.unique h.1 t
  exact s ⟨u.1,h.2.symm.trans u.2⟩

theorem other (s : ¬(trigger z ∧ q=target z)) :
    Fold.fiber true z q=fiber false z q := by
  have warm_f : fiber false z q=Fold.fiber false z q := rfl
  rw [warm_f]
  ext p
  exact ⟨fun h => ⟨change h.1 (exclusion h s) _,h.2⟩,
    fun h => ⟨change h.1 (exclusion h s) _,h.2⟩⟩

theorem off (t : ¬trigger z) :
    cube (Expand.form true z)=cube (form false z) := by
  rw [warm]
  ext p
  exact ⟨fun h => change h (fun n => t (Fold.unique h n).1) _,
    fun h => change h (fun n => t (Fold.unique h n).1) _⟩

theorem location (h : z∈Fold.Row.legal) (q : Space) :
    winding z q ↔ trigger z ∧ q=target z := by
  obtain ⟨x,rfl⟩ := h;exact Fold.located x q

theorem identifies (h : z∈Fold.Row.legal) (q : Space) :
    exceptional z q ↔ winding z q := by
  constructor
  · rintro ⟨⟨p,u⟩,n⟩
    by_contra v
    have s := (location h q).not.mp v
    have m : q∈box z := u.2 ▸ old_box u.1
    rw [other s] at n
    exact n (single m _)
  intro w
  refine ⟨?_,(nontrivial w).1⟩
  obtain ⟨f,_,p,_⟩ := w
  exact ⟨f 0,p 0⟩

theorem anomaly (h : z∈Fold.Row.legal) :
    (∃! q, exceptional z q) ↔ trigger z := by
  simp_rw [identifies h]
  exact Fold.Leaf.intrinsic h
theorem unfilled (h : z∈Fold.Row.legal) (c : clean z) :
    ¬ContractibleSpace ↥(cube (Expand.form true z)) ↔ trigger z := by
  refine ⟨fun k => ?_,fun t => (nontrivial ((location h _).mpr ⟨t,rfl⟩)).2⟩
  by_contra t
  rw [off t] at k
  exact k (contract c false)
theorem synchronized (h : z∈Fold.Row.legal) (c : clean z) :
    (¬ContractibleSpace ↥(cube (Expand.form true z)) ↔ ∃! q, exceptional z q) ∧
    ((∃! q, exceptional z q) ↔ ¬Thread.best (Expand.emit true z) (Fold.anchor z)) ∧
    ContractibleSpace ↥(cube (form true z)) ∧
    (∀ q∈box z, ContractibleSpace ↥(fiber true z q)) := by
  rw [unfilled h c,anomaly h,Fold.cold,not_not]
  exact ⟨Iff.rfl,Iff.rfl,contract c _,fun _ a => single a _⟩
end
end KnotRoundTrip.Next.Overall.Cap
