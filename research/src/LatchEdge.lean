import LatchLogic
import LatchPrint

/-! The selected positive index is the end of the initial run of
true wires. This is forced by the original OR chain, its terminal
and the single-neighbor clauses. Every offered index is an edge
of the original graph, without an assumed direction or crossing. -/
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

def near (G : Graph) (i : ℕ) :=
  0 < i ∧ i<G.size ∧ G.exclude 0 i=false ∧ G.exclude i 0=false
def option (G : Graph) (z : W) (i : ℕ) : TotalAssignment := fun k =>
  decide (k<3 ∨ k=site z i ∨ (startAt z+G.size ≤ k ∧ k<startAt z+G.size+i) ∨ k=post G z)
def valid (G : Graph) (z : W) (a : TotalAssignment) :=
  signal G z a ∧ Flags.qualifies G z a

theorem last (G : Graph) (z : W) : post G z=startAt z+G.size+G.size := by
  have := G.pos
  unfold post
  rw [wire,ite_eq_right G.pos.ne'];omega

theorem edge (t : valid G z a) (l : 0 < i) (p : i<G.size) (v : a (site z i)=true) :
    near G i := by
  have o : Flags.bit a z 0=true := by rw [Flags.val_bit,ite_eq_left rfl,t.1.1.2.1];rfl
  have u : Flags.bit a z i=true := by rw [Flags.val_bit,ite_eq_right l.ne',v]
  refine ⟨l,p,Bool.eq_false_iff.mpr (fun q => ?_),Bool.eq_false_iff.mpr (fun q => ?_)⟩
  · have b := t.2.2.2 0 G.pos i p q
    simp [o,u] at b
  have b := t.2.2.2 i p 0 G.pos q
  simp [o,u] at b

theorem future (t : valid G z a) (l : 0 < j) (p : j≤G.size) (b : a (wire G z j)=true) :
    ∃ i, j≤ i ∧ i<G.size ∧ a (site z i)=true := by
  induction p using Nat.decreasingInduction with
  | self => rw [t.2.1] at b;contradiction
  | of_succ j r ih =>
    rcases t.2.2.1 _ r with c|c|c
    · rw [c] at b;contradiction
    · rw [Flags.val_bit,ite_eq_right l.ne'] at c
      exact ⟨_,le_rfl,r,c⟩
    obtain ⟨i,h,u,v⟩ := ih (by omega) c
    exact ⟨i,by omega,u,v⟩

theorem backwire (t : valid G z a) (l : 0 < i) (p : i<G.size) (v : a (site z i)=true)
    (k : 0 < j) (r : j≤G.size) :
    a (wire G z j)=true ↔ j≤ i := by
  constructor
  · intro h
    obtain ⟨f,w,q,u⟩ := future t k r h
    rw [t.1.2.2 _ l p _ (by omega) q v u]
    exact w
  intro h
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases e : j=0
    · subst j;exact t.1.1.2.2.1
    have f : a (wire G z j)=true := ih (by omega) (by omega) (by omega)
    rcases t.2.2.1 j (by omega) with u|u|u
    · rw [u] at f;contradiction
    · rw [Flags.val_bit,ite_eq_right e] at u
      have := t.1.2.2 _ l p _ (by omega) (by omega) v u
      omega
    exact u

theorem status (l : 0 < i) (p : i<G.size) (z : W) :
    ∀ j, j<G.size → option G z i (site z j)=decide (j=i) := by
  intro j r
  have := (Flags.before G z).1
  rw [option,last,site,site]
  apply decide_eq_decide.mpr
  omega

theorem marks (l : 0 < i) (p : i<G.size) (z : W) (k : 0 < j) (r : j≤G.size) :
    option G z i (wire G z j)=true ↔ j≤ i := by
  have := (Flags.before G z).1
  rw [option,wire,ite_eq_right k.ne',decide_eq_true_iff,site,last]
  omega

theorem match_prefix (t : valid G z a) (h : a 0=true) (u : a 1=true)
    (l : 0 < i) (p : i<G.size) (v : a (site z i)=true) (k : ℕ) (s : k≤endAt G z) :
    a k = option G z i k := by
  have big := (Flags.before G z).1
  have e := last G z
  rw [endAt] at s
  by_cases b : k<3
  · have j : a k=true := by interval_cases k;exact h;exact u;exact t.1.1.1
    rw [j,option,decide_eq_true (.inl b)]
  by_cases o : k<startAt z
  · rw [t.1.2.1 k (by omega) o,option,site,decide_eq_false (by omega)]
  by_cases f : k<startAt z+G.size
  · have y : k=site z (k-startAt z) := by unfold site;omega
    rw [y,status l p z _ (by omega)]
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_iff]
    refine ⟨fun j => ?_,fun j => by rw [j,v]⟩
    by_cases e : k-startAt z=0
    · rw [e,t.1.1.2.1] at j;contradiction
    exact t.1.2.2 (k-startAt z) (by omega) (by omega) i l p j v
  by_cases g : k<post G z
  · let j := k-(startAt z+G.size)+1
    have r : 0 < j := Nat.succ_pos _
    have m : j≤G.size := by unfold j;omega
    have y : k=wire G z j := by rw [wire,ite_eq_right r.ne'];unfold j;omega
    rw [y]
    exact Bool.eq_iff_iff.mpr ((backwire t l p v r m).trans (marks l p z r m).symm)
  by_cases lastbit : k=post G z
  · rw [lastbit,t.1.1.2.2.2.1,option,decide_eq_true (.inr (.inr (.inr rfl)))]
  rw [show k=endAt G z by unfold endAt;omega,t.1.1.2.2.2.2,option,site,endAt,decide_eq_false (by omega)]
end
end KnotRoundTrip.Next.Latch
