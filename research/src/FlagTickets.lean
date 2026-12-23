import FlagUnique

/-! Existing sample tickets, including the maximal ticket 111,
are legal in both new CNFs. The assignment is zero beyond the
last displayed bit. It realizes the first singleton of ANY graph.
Every native address threshold therefore has the same answer. -/
namespace KnotRoundTrip.Next.Flags
open Complexity Complexity.SAT BarrierRoundTrip
open Elevator.Middle (W)
open Chambers (width vertex)
open Chambers.Geo (Space cube corner)
open Spot (spare proj cut)
open Spot.Ordered (code)
open unitInterval
open scoped Classical
noncomputable section
variable {G : Graph} {z w : W} {d : Bool} {x y p : Space} {i j : ℕ} {a : TotalAssignment}
open TapeCuts (skip)
open Spot (project rest data)
open Spot.Free (board)

open Spot.Ordered (sample ticket reply)
open Spot.Ordered renaming crown → peakWord
open Shores (span payload)
open Thread (best)

theorem empty_tail (G : Graph) (u : ∀ i, startAt z≤ i → a i=false) :
    qualifies G z a := by
  have v (i : ℕ) : bit a z i=decide (i=0) := by
    rw [val_bit,u (site z i) (Nat.le_add_right _ _)]
    by_cases t : i=0 <;> simp [t]
  refine ⟨u _ (before G z).2,fun i _ => ?_,fun i _ j _ h => ?_⟩
  · by_cases e : i=0
    · exact .inr (.inl (by simp [v,e]))
    exact .inl (u _ (by rw [wire,ite_eq_right e];omega))
  by_cases e : i=0
  · have m : j≠0 := fun k => Bool.false_ne_true ((G.loop 0).symm.trans (by rwa [e,k] at h))
    exact .inr (by simp [v,m])
  exact .inl (by simp [v,e])

theorem retained {t : W} (m : ThreeSAT.Witness (code d z) t) (h : t.length≤startAt z)
    (G : Graph) : ThreeSAT.Witness (text G d z) t := by
  obtain ⟨l,r⟩ := (Inside.Channel.truth (Spot.Ordered.exact _ _) _).mp m
  have u : width (Spot.Ordered.print d z)≤width (formula G d z) := by
    rw [width,width,formula,CNF.encode_append,List.length_append];omega
  exact (Inside.Channel.truth (typed G d z) _).mpr ⟨l.trans u,(logic _ _ _ _).mpr
    ⟨r,empty_tail _ (fun _ q => Assignment.get_of_length_le (h.trans q))⟩⟩

theorem tickets (G : Graph) (d : Bool) (l : i<w.length+2) :
    ThreeSAT.Witness (text G d (board w)) (sample (board w) i) := by
  apply retained (Spot.Ordered.is_witness d l)
  cases i with
  | zero => exact (before G _).1.le
  | succ i =>
    have p : Spot.Ordered.site (board w) i<cut (board w) :=
      (Spot.Ordered.used (w:=w) (i:=i) (by omega)).2.1
    rw [sample,Spot.Ordered.length_single,startAt,spare];omega

theorem yes (G : Graph) (d : Bool) (w : W) : text G d (board w)∈ThreeSAT.language :=
  (ThreeSAT.mem_language_iff_witness _).mpr ⟨_,tickets G d (i:=0) (by omega)⟩

theorem below {t : W} (h : Assignment.get t 1=true) (u : Assignment.get t 2=false) (n : ℕ) :
    Shape.encode n t≤Shape.encode n ticket := by
  rcases t with _|⟨b,_|⟨c,t⟩⟩
  · exact (Bool.false_ne_true h).elim
  · exact (Bool.false_ne_true h).elim
  change c=true at h;subst c
  cases b
  · simp only [Shape.encode,ticket,doubleBits_cons,List.cons_append]
    exact le_of_lt (List.Lex.cons (List.Lex.rel (by decide : false<true)))
  cases t with
  | nil =>
    simp only [Shape.encode,ticket,doubleBits_cons,List.cons_append,show doubleBits []=[] from rfl,List.nil_append]
    apply le_of_lt
    repeat first | exact List.Lex.rel (by decide : false<true) | apply List.Lex.cons
  | cons b t =>
    change b=false at u;subst b
    simp only [Shape.encode,ticket,doubleBits_cons,List.cons_append]
    apply le_of_lt
    repeat first | exact List.Lex.rel (by decide : false<true) | apply List.Lex.cons

theorem bound {t : W} (h : ThreeSAT.Witness (text G d (board w)) t) (n : ℕ) :
    Shape.encode n t≤Shape.encode n ticket := by
  have k := ((Inside.Channel.truth (typed _ _ _) _).mp h).2
  have p := (original _ _ _).mp ((logic _ _ _ _).mp k).1
  cases e : Assignment.get t 2 with
  | false => exact below p.1.1 e n
  | true =>
    have a : Assignment.get t 0=true := by rw [p.1.2,e];simp
    have b := p.2.1.1
    rw [Spot.Free.public_data] at b
    exact Spot.Ordered.maximum_code n t a p.1.1 e (Spot.Free.forced w e b)

theorem highest (G : Graph) (d : Bool) (w : W) :
    best (text G d (board w)) (peakWord (text G d (board w))) := by
  let x := text G d (board w)
  obtain ⟨a,t,_⟩ := Thread.max_unique x
  obtain ⟨_,v,c⟩ := Twin.canonical t (yes _ _ _)
  have m : a≤peakWord x := c.trans_le (bound v _)
  have p : ThreeSAT.Witness x ticket := tickets G d (w:=w) (i:=0) (by omega)
  exact (le_antisymm m (t.2 _ (Shape.accepted p))) ▸ t

theorem same_reply (G : Graph) (w a : W) :
    reply peakWord (pair (text G false (board w)) a)=reply peakWord (pair (text G true (board w)) a) := by
  rw [Spot.Ordered.spec (highest G false w),Spot.Ordered.spec (highest G true w)]
  simp only [Positive.accepts (highest G false w),Positive.accepts (highest G true w),
    peakWord,span,same_length]

end
end KnotRoundTrip.Next.Flags
