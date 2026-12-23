import FoldLex
import FoldChoice

/-! A literal positive address can be named before the challenge
has been solved. The late disjunction S or marker prevents an
early delimiter from winning. No assumption on the padding of the
competing word is made. -/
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

def ticket (z : W) := Assignment.ofFn (L z) (top z)
def key (z : W) := Shape.encode (span (emit false z)) (ticket z)
theorem key_eq (d : Bool) (z : W) : key z=Shape.encode (span (emit d z)) (ticket z) := by
  rw [key,span,span,length d]
theorem ticket_size (z : W) : (ticket z).length=L z := Assignment.ofFn_length _ _
theorem assigned (z : W) (h : i<L z) : Assignment.get (ticket z) i=top z i :=
  Assignment.ofFn_get _ h
theorem ticket_ok (q : clean z) (d : Bool) :
    ThreeSAT.Witness (emit d z) (ticket z) := by
  rw [emit,Inside.Channel.truth (Expand.shape _ _),ticket_size,←CNF.evalTotal_get_internal]
  refine ⟨(aligned d z).ge,?_⟩
  rw [ticket,←aligned d z,Filling.writes]
  exact (Chambers.full (Expand.full_ok q d)).2
theorem fixed (q : clean z) (d : Bool) :
    candidate (emit d z) (key z) ∧ ThreeSAT.Witness (emit d z) (payload (key z)) := by
  rw [key_eq d,Shape.decoded]
  exact ⟨Shape.accepted (ticket_ok q d),ticket_ok q d⟩

theorem enough (u : ThreeSAT.Witness (emit d z) v) :
    v.length≤L z ∧ 3+N z<v.length ∧ Expand.solution d z (Assignment.get v) := by
  obtain ⟨l,r⟩ := (Inside.Channel.truth (Expand.shape _ _) _).mp u
  have q := (Expand.iff_solution _ _ (Assignment.get v)).mp r
  refine ⟨l.trans_eq (aligned _ _),?_,q⟩
  by_contra! t
  have c (j : ℕ) (h : 3≤j) : inside z (Assignment.get v) j=false :=
    Assignment.get_of_length_le (by omega : v.length≤j+N z)
  rcases q.2.1.2.2.1 with e|e
  · exact Bool.false_ne_true ((c _ le_rfl).symm.trans e)
  exact Bool.false_ne_true ((c _ (by decide : 3≤4)).symm.trans e)

theorem base_bound (u : ThreeSAT.Witness (emit d z) v)
    (h : ¬(d=true ∧ trigger z)) (n : ℕ) :
    Shape.encode n v≤Shape.encode n (ticket z) := by
  obtain ⟨l,t,p⟩ := enough u
  have m : v.length≤(ticket z).length := l.trans_eq (ticket_size z).symm
  refine cap m (fun k => ?_) ?_ n
  · rw [ticket_size] at k
    rw [assigned _ k];exact outside (by omega) (by omega)
  intro i b r f
  rw [assigned _ (b.trans_le l)]
  by_cases w : i<N z
  · rw [at_prefix _ w];exact below p.1 w f
  by_cases o : i=2+N z
  · subst i
    have q (i) (k : i<2+N z) (a : N z≤ i) : Assignment.get v i=true :=
      (r i k).trans ((assigned z (k.trans (by omega))).trans (outside a k.ne))
    have e : high z (Assignment.get v) :=
      ⟨q _ (by omega) le_rfl,q (1+N z) (by omega) (by omega),f⟩
    exact (h ⟨(activated p e).1,(activated p e).2.1⟩).elim
  exact outside (by omega) o

theorem higher (h : trigger z) :
    ∃ a, candidate (emit true z) a ∧ key z<a := by
  obtain ⟨a,t,k⟩ := (real z).mp h
  let v := Assignment.ofFn (L z) a
  have l : v.length=L z := Assignment.ofFn_length _ _
  have y : ThreeSAT.Witness (emit true z) v := by
    rw [emit,Inside.Channel.truth (Expand.shape _ _),l,←CNF.evalTotal_get_internal]
    refine ⟨(aligned _ _).ge,?_⟩
    rw [show v=Assignment.ofFn (width (form true z)) a by rw [aligned],
      Filling.writes,Chambers.exact t];exact t.2
  have r := room z
  have q := (activated ((exactly _ _ _).mp t).2 k).2.2
  refine ⟨_,Shape.accepted y,?_⟩
  rw [key_eq true]
  have g : 2+N z<L z := by omega
  apply beats (i:=2+N z) (by rw [ticket_size];exact g) (by rw [l];exact g)
  · intro i p
    rw [assigned _ (p.trans g),show Assignment.get v i=a i from Assignment.ofFn_get a (p.trans g)]
    by_cases m : i<N z
    · rw [at_prefix _ m,q _ m]
    rw [outside (by omega) p.ne]
    have f : i=N z ∨ i=1+N z := by omega
    rcases f with rfl|rfl
    · exact k.1.symm
    exact k.2.1.symm
  · rw [assigned _ g,top_fails]
  exact (Assignment.ofFn_get a g).trans k.2.2

theorem peak (q : clean z) (d : Bool) :
    Thread.best (emit d z) (key z) ↔ ¬(d=true ∧ trigger z) := by
  constructor
  · rintro h ⟨rfl,t⟩
    obtain ⟨a,b,v⟩ := higher t
    exact v.not_ge (h.2 _ b)
  intro n
  obtain ⟨a,p,_⟩ := Thread.max_unique (emit d z)
  obtain ⟨_,u,v⟩ := Twin.canonical p ((Expand.truth _ _).mpr q)
  have m : a≤key z := by rw [key_eq d];exact v.trans_le (base_bound u n _)
  exact le_antisymm m (p.2 _ (fixed q d).1) ▸ p
end
end KnotRoundTrip.Next.Overall.Fold
