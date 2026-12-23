import LatchOption

/-! Highest admissible delimiter placement, including short words
and arbitrary suffixes. The anchor is always a positive certificate. -/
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

def anchor : W := [false,true,true]
def mark (G : Graph) (z : W) (i : ℕ) :=
  (List.range (endAt G z)).map (option G z i)
def stub (x : W) := Shape.encode (span x) anchor

theorem witness (G : Graph) (d : Bool) (z v : W) :
    ThreeSAT.Witness (text G d z) v ↔ v.length≤width (formula G d z) ∧
      CNF.evalTotal (Assignment.get v) (formula G d z)=true := by
  rw [text,Inside.Channel.truth (typed _ _ _),←CNF.evalTotal_get_internal];rfl

theorem low (G : Graph) (d : Bool) (w : W) :
    ThreeSAT.Witness (text G d (board w)) anchor := by
  have v : ThreeSAT.Witness (Seam.text G d (board w)) Spot.Ordered.ticket :=
    Seam.tickets _ _ (i:=0) (by omega)
  have o := (Inside.Channel.truth (Seam.typed _ _ _) _).mp v
  have q : head (Assignment.get anchor)=Assignment.get Spot.Ordered.ticket := by
    funext i
    cases i
    · exact first _
    rw [later _ (Nat.succ_pos _)];rfl
  rw [witness,logic,q]
  refine ⟨le_trans (show 3≤width (Seam.formula G d (board w)) from o.1) (enough _ _ _),?_,
    fun t => (Bool.false_ne_true t).elim⟩
  exact o.2

theorem mark_length (G : Graph) (z : W) (i : ℕ) : (mark G z i).length=endAt G z := by
  simp [mark]
theorem reads (e : near G i) (z : W) : Assignment.get (mark G z i) = option G z i := by
  funext k
  by_cases f : k<endAt G z
  · simp [Assignment.get,mark,f]
  rw [Assignment.get_of_length_le (by rw [mark_length];omega)]
  have g := e.2.1
  have b := (Flags.before G z).1
  rw [option,site,last,decide_eq_false (by rw [endAt,last] at f;omega)]

theorem high (e : near G i) (d : Bool) (w : W) :
    ThreeSAT.Witness (text G d (board w)) (mark G (board w) i) := by
  rw [witness,mark_length,reads e]
  exact ⟨(Seam.room G d _).le.trans (enough _ _ _),asserts e _ _⟩

theorem strict (e : near G i) (x z : W) :
    stub x<Shape.encode (span x) (mark G z i) := by
  have t : Assignment.get (mark G z i) 0=true := by
    rw [reads e];exact decide_eq_true (.inl (by decide))
  cases h : mark G z i with
  | nil => rw [h] at t;exact (Bool.false_ne_true t).elim
  | cons b u =>
    rw [h] at t
    change b=true at t;subst b
    simp only [stub,Shape.encode,anchor,SAT.doubleBits_cons,List.cons_append]
    exact List.Lex.cons (List.Lex.rel (by decide : false<true))

theorem small (n : ℕ) (q : Assignment.get v 0=false) (m : Assignment.get v 1=true)
    (k : Assignment.get v 2=true → Assignment.get v 3=false) :
    Shape.encode n v≤Shape.encode n anchor := by
  rcases v with _|⟨b,_|⟨c,t⟩⟩
  · exact (Bool.false_ne_true m).elim
  · exact (Bool.false_ne_true m).elim
  change b=false at q;subst b;change c=true at m;subst c
  rcases t with _|⟨u,r⟩
  · simp only [Shape.encode,anchor,SAT.doubleBits_cons,List.cons_append,show SAT.doubleBits []=[] from rfl,
      List.nil_append]
    apply le_of_lt
    repeat first | exact List.Lex.rel (by decide : false<true) | apply List.Lex.cons
  cases u
  · simp only [Shape.encode,anchor,SAT.doubleBits_cons,List.cons_append]
    apply le_of_lt
    repeat first | exact List.Lex.rel (by decide : false<true) | apply List.Lex.cons
  cases r with
  | nil => exact le_rfl
  | cons d r =>
    have t : d=false := k rfl
    subst d
    simp only [Shape.encode,anchor,SAT.doubleBits_cons,List.cons_append,show SAT.doubleBits []=[] from rfl,
      List.nil_append]
    apply le_of_lt
    repeat first | exact List.Lex.rel (by decide : false<true) | apply List.Lex.cons

theorem low_bound (u : ThreeSAT.Witness (text G d (board w)) v)
    (h : Assignment.get v 0=false) (n : ℕ) :
    Shape.encode n v≤Shape.encode n anchor := by
  have q := ((logic _ _ _ _).mp ((witness _ _ _ _).mp u).2).1
  rw [Seam.logic,Flags.logic,Flags.original] at q
  apply small n h
  · exact (later _ Nat.one_pos).symm.trans q.1.1.1.1
  intro b
  have l := q.1.1.2.1.1
  rw [Spot.Free.public_data] at l
  have v : TapeCuts.skip 2 (head (Assignment.get v)) 0=true := (later _ (by decide : 0<2)).trans b
  exact (later _ (by decide : 0<3)).symm.trans (Spot.Free.forced w v l)
end
end KnotRoundTrip.Next.Latch
