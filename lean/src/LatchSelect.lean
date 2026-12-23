import LatchPeak

/-! A common highest ticket, one per entire middle board. This is a
constructive selector with no original-board argument, side indicator,
truth oracle or geometric primitive. -/
namespace KnotRoundTrip.Next.Latch
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Thread (candidate best ports Built Public)
open Flags (Graph startAt site wire)
open Spot.Free (board)
open Seam (post endAt)
open Shores (span payload)
open Chambers (width vertex trim)
open Chambers.Geo (Space cube corner)
open unitInterval
open scoped Classical ContinuousMap
noncomputable section
variable {G : Graph} {d : Bool} {w z x v : W} {a b : TotalAssignment} {i j : ℕ}

open Fence (source)
def offer (z : W) (i : ℕ) :=
  Shape.encode (span (emit false z)) (if near (source z) i then mark (source z) z i else anchor)
def among (z : W) (R : W → Prop) := ∃ i<(source z).size, R (offer z i)
def highest (z a : W) := ¬among z (Thread.leading a)
def bitAt (z : W) (i : ℕ) := among z (fun a => highest z a ∧ Assignment.get a i=true)
def readout (z : W) := (List.range (span (emit false z))).map (fun i => decide (bitAt z i))
def top (z : W) := if Flags.marked z then readout z else LiftAnswers.solve z

theorem available (w : W) (i : ℕ) (d : Bool) :
    candidate (emit d (board w)) (offer (board w) i) := by
  rw [offer,span,←equal_length d,entry]
  split
  · exact Shape.accepted (high (by assumption) d w)
  exact Shape.accepted (low _ _ _)
theorem contains (h : best (emit d (board w)) v) :
    ∃ i<(source (board w)).size, offer (board w) i=v := by
  rw [entry] at h
  rcases covers h with p|⟨i,e,p⟩
  · refine ⟨0,(source (board w)).pos,?_⟩
    have n : ¬near (source (board w)) 0 := fun m => (lt_irrefl _ m.1)
    rw [offer,ite_eq_right n,span,←equal_length d,entry,p];rfl
  refine ⟨i,e.2.1,?_⟩
  rw [offer,ite_eq_left e,span,←equal_length d,entry,p];rfl

theorem criterion (w : W) (i : ℕ) (d : Bool) :
    highest (board w) (offer (board w) i) ↔
      best (emit d (board w)) (offer (board w) i) := by
  have k := available w i d
  constructor
  · intro n
    obtain ⟨c,p,_⟩ := Thread.max_unique (emit d (board w))
    obtain ⟨j,l,t⟩ := contains p
    refine ⟨k,fun _ u => (p.2 _ u).trans (le_of_not_gt fun s => n ⟨j,l,?_⟩)⟩
    rw [t];exact (Thread.leading_iff _ _ (k.1.trans p.1.1.symm)).mpr s
  rintro t ⟨j,l,s⟩
  have u := available w j d
  exact not_lt_of_ge (t.2 _ u) ((Thread.leading_iff _ _ (k.1.trans u.1.symm)).mp s)

theorem read_bit (h : best (emit d (board w)) v) (i : ℕ) :
    bitAt (board w) i ↔ Assignment.get v i=true := by
  constructor
  · rintro ⟨j,_,n,p⟩
    rwa [←(Thread.max_unique _).unique ((criterion w j d).mp n) h]
  intro p
  obtain ⟨j,l,rfl⟩ := contains h
  exact ⟨j,l,(criterion _ _ d).mpr h,p⟩

theorem best_all (d : Bool) (z : W) : best (emit d z) (top z) := by
  rw [top]
  split
  · rename_i t
    obtain ⟨w,rfl⟩ : ∃ w, z=board w := ⟨_,t⟩
    obtain ⟨v,h,_⟩ := Thread.max_unique (emit d (board w))
    suffices u : readout (board w)=v by rw [u];exact h
    refine List.ext_getElem (by simp only [readout,List.length_map,List.length_range,h.1.1,
      span,equal_length d]) ?_
    intro j _ l
    apply Bool.eq_iff_iff.mpr
    simp only [readout,List.getElem_map,List.getElem_range,decide_eq_true_iff,read_bit h]
    simp [Assignment.get,l]
  rename_i t
  rw [emit,print,ite_eq_right t]
  exact LiftAnswers.selected _

theorem bound_both (z a : W) (d : Bool) :
    Positive.yes (emit false z) a ↔ Positive.yes (emit d z) a := by
  rw [Positive.accepts (best_all false _),Positive.accepts (best_all _ _),span,span,equal_length d]
end
end KnotRoundTrip.Next.Latch
