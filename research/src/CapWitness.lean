import CapWords

/-! A bijection on genuine variable-length certificates, not only on
padded points. Every changed certificate has X=Y=0. -/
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

theorem enough (h : ThreeSAT.Witness (emit d z) w) :
    w.length≤Fold.L z ∧ 3+N z<w.length ∧ accepts d z (Assignment.get w) := by
  obtain ⟨l,r⟩ := (Inside.Channel.truth (typed _ _) _).mp h
  have q := (meaning _ _ _).mp r
  refine ⟨l.trans_eq (bound _ _),?_,q⟩
  by_contra! t
  have c (j : ℕ) (h : 3≤j) : inside z (Assignment.get w) j=false :=
    Assignment.get_of_length_le (by omega : w.length≤j+N z)
  rcases q.2.1.2.2.1 with e|e
  · exact Bool.false_ne_true ((c _ le_rfl).symm.trans e)
  exact Bool.false_ne_true ((c _ (by decide : 3≤4)).symm.trans e)

theorem equivalence (d : Bool) (z w : W) :
    ThreeSAT.Witness (Expand.emit d z) w ↔ ThreeSAT.Witness (emit d z) (flip d z w) := by
  have f (h : N z<w.length) :
      Expand.solution d z (Assignment.get w) ↔ accepts d z (Assignment.get (flip d z w)) :=
    internal (fun _ k => (rest _ _ _ k).symm) (law d h)
  constructor
  · intro p
    obtain ⟨l,t,k⟩ := Fold.enough p
    rw [emit,Inside.Channel.truth (typed _ _),size,←CNF.evalTotal_get_internal,meaning]
    exact ⟨l.trans_eq (bound _ _).symm,(f (by omega)).mp k⟩
  intro p
  obtain ⟨l,t,k⟩ := enough p
  rw [size] at l t
  rw [Expand.emit,Inside.Channel.truth (Expand.shape _ _),←CNF.evalTotal_get_internal,Expand.iff_solution]
  exact ⟨l.trans_eq (Fold.aligned _ _).symm,(f (by omega)).mpr k⟩

theorem truth (d : Bool) (z : W) : emit d z∈ThreeSAT.language ↔ clean z := by
  rw [←Expand.truth z d,ThreeSAT.mem_language_iff_witness,ThreeSAT.mem_language_iff_witness]
  constructor
  · rintro ⟨w,p⟩
    exact ⟨_,(equivalence d z (flip d z w)).mpr (by rw [twice d z];exact p)⟩
  rintro ⟨w,p⟩;exact ⟨_,(equivalence d z w).mp p⟩
theorem uniform (d : Bool) (z : W) :
    flag d z (Fold.ticket z)=false ∧ flip d z (Fold.ticket z)=Fold.ticket z := by
  have v := Fold.room z
  have h : Assignment.get (Fold.ticket z) (1+N z)=true := by
    rw [Fold.assigned _ (by omega),Fold.at_level];rfl
  have r : flag d z (Fold.ticket z)=false := by simp [flag,h]
  exact ⟨r,ite_eq_right (by rw [r];decide)⟩
theorem span_eq (d : Bool) (z : W) : span (emit d z)=span (Expand.emit d z) := by
  rw [span,span,same]
theorem enc (d : Bool) (z : W) : Fold.key z=Shape.encode (span (emit d z)) (Fold.ticket z) := by
  rw [span_eq,Fold.key_eq d]
theorem accepted (c : clean z) (d : Bool) :
    candidate (emit d z) (Fold.key z) ∧ ThreeSAT.Witness (emit d z) (payload (Fold.key z)) := by
  have e := (equivalence d z _).mp (Fold.ticket_ok c d)
  rw [(uniform d z).2] at e
  rw [enc d,Shape.decoded];exact ⟨Shape.accepted e,e⟩
end
end KnotRoundTrip.Next.Overall.Cap
