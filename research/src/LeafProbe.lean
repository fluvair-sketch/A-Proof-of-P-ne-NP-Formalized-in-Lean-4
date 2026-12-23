import LeafTicket

/-! The K15 copier probes the genuine high bit of the geometrically
defined XY square, shifted by the marginal prefix. Reading an arbitrary
witness instead of the maximum would not justify the conclusion. -/
namespace KnotRoundTrip.Next.Overall.Fold.Leaf
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Thread (candidate Built Public)
open Register (Gate exactSecond)
open Plain (price sound discarded)
open Expand (emit)
open Elevator.Middle (col)
open Cache (candidates)
open scoped Classical
noncomputable section
variable {x w y u v z : W} {i j m n : ℕ} {d : Bool} {φ : CNF} {k : ℕ}

open Shores (payload span)

def sensor (z a : W) := Assignment.get a (2+N z)
def probe (z a : W) (v : K15Board.W) :=
  K15Board.cut false (sensor z a) (sensor z a) v

theorem copy (z a : W) : (∃ v, probe z a v) ↔ sensor z a=false := by
  refine ⟨fun ⟨_,h⟩ => (K15Board.through h).1.symm,?_⟩
  intro t
  exact ((K15Board.copier false (sensor z a) (sensor z a)).mpr ⟨t.symm,rfl⟩).exists

theorem low_bound (u : ThreeSAT.Witness (emit d z) v)
    (q : sensor z v=false) (n : ℕ) :
    Shape.encode n v≤Shape.encode n (ticket z) := by
  obtain ⟨l,t,p⟩ := enough u
  have m : v.length≤(ticket z).length := l.trans_eq (ticket_size z).symm
  refine cap m (fun k => ?_) ?_ n
  · rw [ticket_size] at k
    rw [assigned _ k];exact outside (by omega) (by omega)
  intro i b _ f
  rw [assigned _ (b.trans_le l)]
  by_cases r : i<N z
  · rw [at_prefix _ r];exact below p.1 r f
  have k : i≠2+N z := by rintro rfl;exact Bool.false_ne_true (q.symm.trans f)
  exact outside (le_of_not_gt r) k

theorem base_bit (c : clean z) : sensor z (payload (anchor z))=false := by
  have t := room z
  rw [anchor,ite_eq_left c,key,Shape.decoded,sensor,assigned _ (by omega),top_fails]

theorem maximum (c : clean z) (h : Thread.best (emit d z) w) :
    sensor z (payload w)=false ↔ Thread.best (emit d z) (anchor z) := by
  constructor
  · intro q
    obtain ⟨_,v,e⟩ := Twin.canonical h ((Expand.truth _ _).mpr c)
    have r : w≤key z := by rw [key_eq d];exact e.trans_le (low_bound v q _)
    have f : w=key z := le_antisymm r (h.2 _ (fixed c d).1)
    rw [anchor,ite_eq_left c,←f];exact h
  intro r
  rw [(Thread.max_unique _).unique h r];exact base_bit c

theorem k15 (p : z∈Row.legal) (c : clean z) (h : Thread.best (emit true z) w) :
    (¬∃ v, probe z (payload w) v) ↔ phase z := by
  rw [copy,maximum c h,cold,not_not,intrinsic p]

theorem switch_count (u v : W) (d : Bool) {a : W}
    (t : Thread.best (emit true (exhibit u v d)) a) :
    let z := exhibit u v d
    (∃ w, probe z (payload (shared u v)) w) ∧
    ((¬∃ w, probe z (payload a) w) ↔ u∈SAT.language ∧ (d=true ∨ v∈SAT.language)) := by
  have b := natural u v d
  have e := ((canonical_iff _).mp b).1
  have c := b.2.2.1
  refine ⟨(copy _ _).mpr ?_,(k15 e c t).trans (meanings _ _ _)⟩
  rw [←same_address u v d];exact base_bit c
end
end KnotRoundTrip.Next.Overall.Fold.Leaf
