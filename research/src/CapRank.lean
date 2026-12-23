import CapWitness

/-! The literal maximum, with the original variable-length delimiter,
is fixed. This proof does not assert order preservation among all
the lower tickets. -/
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

open Fold (ticket key)
theorem below_key (u : ThreeSAT.Witness (emit d z) v)
    (q : Fold.Leaf.sensor z v=false) (n : ℕ) :
    Shape.encode n v≤Shape.encode n (ticket z) := by
  obtain ⟨l,t,p⟩ := enough u
  have m : v.length≤(ticket z).length := l.trans_eq (Fold.ticket_size z).symm
  refine Fold.cap m (fun k => ?_) ?_ n
  · rw [Fold.ticket_size] at k
    rw [Fold.assigned _ k];exact Fold.outside (by omega) (by omega)
  intro i b _ f
  rw [Fold.assigned _ (b.trans_le l)]
  by_cases r : i<N z
  · rw [Fold.at_prefix _ r];exact below p.1 r f
  have k : i≠2+N z := by rintro rfl;exact Bool.false_ne_true (q.symm.trans f)
  exact Fold.outside (le_of_not_gt r) k

theorem low_flag (q : flag d z w=true) : Fold.Leaf.sensor z w=false := by
  simp [flag] at q
  exact q.2.2
theorem key_kept (d : Bool) (z : W) : flag d z (payload (key z))=false := by
  rw [key,Shape.decoded];exact (uniform d z).1

theorem original (h : clean z) (p : Thread.best (Expand.emit d z) w) :
    candidate (emit d z) w := by
  obtain ⟨_,u,e⟩ := Twin.canonical p ((Expand.truth _ _).mpr h)
  have n : flag d z (payload w)≠true := by
    intro q
    have t : w≤key z := by
      rw [Fold.key_eq d]
      exact e.trans_le (Fold.Leaf.low_bound u (low_flag q) _)
    have f := le_antisymm t (p.2 _ (Fold.fixed h d).1)
    rw [f,key_kept] at q;contradiction
  have v := (equivalence d z _).mp u
  rw [flip,ite_eq_right n] at v
  have k := Shape.accepted v
  rw [span_eq,←e] at k;exact k

theorem restored (h : clean z) (p : Thread.best (emit d z) w) :
    candidate (Expand.emit d z) w := by
  obtain ⟨_,u,e⟩ := Twin.canonical p ((truth _ _).mpr h)
  have n : flag d z (payload w)≠true := by
    intro q
    have t : w≤key z := by
      rw [enc d]
      exact e.trans_le (below_key u (low_flag q) _)
    have f := le_antisymm t (p.2 _ (accepted h d).1)
    rw [f,key_kept] at q;contradiction
  have v : ThreeSAT.Witness (Expand.emit d z) (payload w) :=
    (equivalence d z _).mpr (by rw [flip,ite_eq_right n];exact u)
  have k := Shape.accepted v
  rw [←span_eq,←e] at k;exact k

theorem zero_case (n : ¬clean z) (d : Bool) :
    Thread.best (emit d z) (Shores.repeated (Expand.emit d z) false) := by
  obtain ⟨a,h,_⟩ := Thread.max_unique (emit d z)
  have p := mt (Thread.answer h).1.mp (mt (truth _ _).mp n)
  have e := h.1.2.resolve_right (fun v => p v.1)
  rw [e,Shores.repeated,span_eq] at h;exact h

theorem greatest (z : W) (d : Bool) (w : W) :
    Thread.best (emit d z) w ↔ Thread.best (Expand.emit d z) w := by
  by_cases t : clean z
  · obtain ⟨a,p,_⟩ := Thread.max_unique (emit d z)
    obtain ⟨b,r,_⟩ := Thread.max_unique (Expand.emit d z)
    have e : b=a := le_antisymm (p.2 b (original t r)) (r.2 a (restored t p))
    subst b
    exact ⟨fun q => ((Thread.max_unique _).unique p q) ▸ r,
      fun q => ((Thread.max_unique _).unique r q) ▸ p⟩
  have p := zero_case t d
  have q := Fold.fallback t d
  exact ⟨fun v => ((Thread.max_unique _).unique p v) ▸ q,
    fun v => ((Thread.max_unique _).unique q v) ▸ p⟩

theorem answers (d : Bool) (z u : W) :
    Positive.yes (emit d z) u ↔ Positive.yes (Expand.emit d z) u := by
  obtain ⟨w,p,_⟩ := Thread.max_unique (emit d z)
  rw [Spot.Ordered.threshold p,Spot.Ordered.threshold ((greatest _ _ _).mp p),span_eq]
end
end KnotRoundTrip.Next.Overall.Cap
