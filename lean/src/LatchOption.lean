import LatchEdge

/-! A genuine positive witness for each neighbor. This proves
the converse without fetching any part of the old source board. -/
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

open TapeCuts (skip)

theorem bit (e : near G i) (z : W) (h : j<G.size) :
    Flags.bit (option G z i) z j=true ↔ j=0 ∨ j=i := by
  rw [Flags.val_bit,status e.1 e.2.1 z _ h]
  by_cases q : j=0
  · simp [q,e.1.ne]
  simp [q]

theorem fits (e : near G i) (z : W) : Flags.qualifies G z (option G z i) := by
  refine ⟨Bool.eq_false_iff.mpr (fun q =>
    e.2.1.not_ge ((marks e.1 e.2.1 z G.pos le_rfl).mp q)),?_,?_⟩
  · intro j h
    by_cases m : j=0 ∨ j=i
    · exact .inr (.inl ((bit e z h).mpr m))
    have k : 0 < j := Nat.pos_of_ne_zero (fun u => m (.inl u))
    by_cases b : j≤ i
    · exact .inr (.inr ((marks e.1 e.2.1 z (Nat.succ_pos _) h).mpr (by omega)))
    exact .inl (Bool.eq_false_iff.mpr (mt (marks e.1 e.2.1 z k h.le).mp b))
  intro j h l t f
  by_contra! n
  have u := (bit e z h).mp (Bool.eq_true_of_not_eq_false n.1)
  have v := (bit e z t).mp (Bool.eq_true_of_not_eq_false n.2)
  rcases u with rfl|rfl <;> rcases v with rfl|rfl <;>
    simp only [Graph.loop,e.2.2.1,e.2.2.2] at f <;> contradiction

theorem emits (e : near G i) (z : W) : signal G z (option G z i) := by
  have u := e.2.1
  have v := (Flags.before G z).1
  have h := e.1
  refine ⟨⟨decide_eq_true (.inl (by decide)),?_,?_,?_,?_⟩,?_,?_⟩
  · rw [status h u z 0 G.pos,decide_eq_false h.ne]
  · exact (marks h u z Nat.one_pos G.pos).mpr h
  · exact decide_eq_true (.inr (.inr (.inr rfl)))
  · rw [option,endAt,site,last,decide_eq_false (by omega)]
  · intro j l t
    rw [option,site,last,decide_eq_false (by omega)]
  intro j _ p k _ q
  rw [status h u z j p,status h u z k q,decide_eq_true_iff,decide_eq_true_iff]
  exact fun a b => a.trans b.symm

theorem old_ok (w : W) (p : a 0=true) (q : a 1=true)
    (v : ∀ i, 3 ≤ i → i<startAt (board w) → a i=false) :
    CNF.evalTotal a (Spot.Ordered.print true (board w))=true := by
  let z := board w
  have t : 3<startAt z := by unfold startAt;have := (Spot.space z).1;omega
  have h := Spot.spacer z
  have s : Spot.project z a=Chambers.zero := by
    funext i
    by_cases b : i<Spot.n z
    · rw [Spot.visible _ _ _ b]
      exact v (i+Spot.cut z) (by omega) (by change i+Spot.cut z < startAt z;unfold startAt Spot.spare;omega)
    exact ite_eq_right b
  have m : CNF.evalTotal (Spot.project z a) (Elevator.Middle.expand z)=true :=
    s.symm ▸ (Spot.Free.yes w).2.2
  have f : CNF.evalTotal (skip (Spot.cut z) a) (Elevator.Middle.expand z)=true := by
    refine Eq.trans ?_ m
    apply CNF.evalTotal_eq_of_agree_internal
    intro c r l d
    exact (Spot.visible _ _ _ (Nat.lt_succ_of_le (((Clause.var_le_maxVar d).trans
      (CNF.clause_maxVar_le_maxVar r)).trans (CNF.maxVar_le_encode_length _)))).symm
  rw [Flags.original,Spot.Free.public_data]
  exact ⟨⟨q,p⟩,⟨Spot.Free.good w (v 3 le_rfl t),f⟩,fun _ => s⟩

theorem asserts (e : near G i) (w : W) (d : Bool) :
    CNF.evalTotal (option G (board w) i) (formula G d (board w))=true := by
  let z := board w
  let a := option G z i
  have r : a 0=true := decide_eq_true (.inl (by decide))
  have p : a 1=true := decide_eq_true (.inl (by decide))
  have s := emits e z
  have j : head a=a := by rw [head,←r,Function.update_eq_self]
  rw [logic,j,Seam.logic,Flags.logic]
  exact ⟨⟨⟨old_ok w r p s.2.1,fits e z⟩,
    fun h => (Bool.false_ne_true (h.symm.trans s.1.1)).elim,
    fun _ h => (Bool.false_ne_true (h.symm.trans s.1.2.2.2.1)).elim⟩,fun _ => s⟩

theorem recovers (h : CNF.evalTotal a (formula G d z)=true) (u : a 0=true) :
    ∃ i, near G i ∧ ∀ k, k≤endAt G z → a k = option G z i k := by
  have l := (logic _ _ _ _).mp h
  have j : head a=a := by rw [head,←u,Function.update_eq_self]
  rw [j,Seam.logic,Flags.logic] at l
  have v : valid G z a := ⟨l.2 u,l.1.1.2⟩
  obtain ⟨i,r,p,a⟩ := future v Nat.one_pos G.pos v.1.1.2.2.1
  exact ⟨_,edge v r p a,match_prefix v u ((Flags.original _ _ _).mp l.1.1.1).1.1 r p a⟩
end
end KnotRoundTrip.Next.Latch
