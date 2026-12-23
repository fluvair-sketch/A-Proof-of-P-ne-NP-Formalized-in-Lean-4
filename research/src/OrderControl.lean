import OrderTop

/-! The unbounded Free control now has a common peak with the
switch on. Its payload is 111. Every lift from the recoded board
preserves the visible part, including that of this exact peak. -/
namespace KnotRoundTrip.Next.Spot.Ordered
open Complexity Complexity.SAT BarrierRoundTrip
open Elevator.Middle (W)
open Thread (best)
open Shores (span payload)
open scoped Classical
noncomputable section

def ticket : W := [true,true,true]
def crown (x : W) := Shape.encode (span x) ticket

theorem crown_fp : crown∈FP := Carrier.address_fp id_mem_FP (constFn_mem_FP ticket)

theorem approved (w : W) :
    ThreeSAT.Witness (code false (Free.board w)) ticket := by
  let z := Free.board w
  have h := ((Inside.Channel.truth (shape _ _) _).mp (Free.approved w)).2
  have t : reflect false (Assignment.get Free.ticket)=Assignment.get ticket := by
    funext i
    rcases i with _|_|i
    · simp [reflect,flipAt,ticket,Free.ticket,Assignment.get]
    · simp [reflect,flipAt,ticket,Free.ticket,Assignment.get]
    rw [keep _ _ _ (by omega)];rfl
  have p := (translation false z (Assignment.get Free.ticket)).mpr h
  rw [t] at p
  apply (Inside.Channel.truth (exact false z) _).mpr
  have big : 2<Chambers.width (print false z) := by
    rw [←capacity];exact large true z
  exact ⟨big,p⟩

theorem maximum_code (n : ℕ) (v : W)
    (p : Assignment.get v 0=true) (q : Assignment.get v 1=true)
    (r : Assignment.get v 2=true) (t : Assignment.get v 3=false) :
    Shape.encode n v≤Shape.encode n ticket := by
  rcases v with _|⟨a,_|⟨b,_|⟨c,v⟩⟩⟩
  · exact (Bool.false_ne_true p).elim
  · exact (Bool.false_ne_true r).elim
  · exact (Bool.false_ne_true r).elim
  change a=true at p;change b=true at q;change c=true at r
  subst a;subst b;subst c
  cases v with
  | nil => exact le_rfl
  | cons d v =>
    change d=false at t;subst d
    simp only [Shape.encode,ticket,doubleBits_cons,List.cons_append,show doubleBits []=[] from rfl,
      List.nil_append]
    apply le_of_lt
    exact List.Lex.cons (List.Lex.cons (List.Lex.cons (List.Lex.cons (List.Lex.cons
      (List.Lex.cons (List.Lex.cons (List.Lex.rel (by decide : false<true))))))))

theorem peak (w : W) :
    best (code false (Free.board w)) (crown (code false (Free.board w))) := by
  let z := Free.board w
  let x := code false z
  obtain ⟨a,t,_⟩ := Thread.max_unique x
  have u := approved w
  have y : x∈ThreeSAT.language := (ThreeSAT.mem_language_iff_witness _).mpr ⟨_,u⟩
  obtain ⟨_,v,c⟩ := Twin.canonical t y
  let α := Assignment.get (payload a)
  have high : α 2=true := (same_best (Free.yes _) t).2.1
  have r := labels false v
  have val : CNF.evalTotal α (print false z)=true := ((Inside.Channel.truth (exact _ _) _).mp v).2
  have o : CNF.evalTotal α (rest z)=true := ((eval _ _ _).mp val).2
  rw [rest,Pinned.eval_append,Bool.and_eq_true,Pinned.eval_append,Bool.and_eq_true,
    TapeCuts.eval_shift,Free.public_data] at o
  have f : α 3=false := Free.forced w (a:=TapeCuts.skip 2 α) high o.1.1
  have m : a≤crown x := c.trans_le (maximum_code _ _ (r.2.trans high) r.1 high f)
  have e : a=crown x := le_antisymm m (t.2 _ (Shape.accepted u))
  exact e ▸ t

theorem unchanged_top (d : Bool) (z : W) :
    crown (code d z)=crown (code false z) := by
  simp only [crown,span,len]

theorem valid_both (d : Bool) (w : W) :
    best (code d (Free.board w)) (crown (code d (Free.board w))) := by
  rw [unchanged_top];cases d
  · exact peak _
  exact (same_best (Free.yes _) (peak w)).1

theorem output (d : Bool) (w : W) :
    ThreeSAT.Witness (code d (Free.board w)) ticket ∧ (¬∃ v, k15 ticket v) := by
  refine ⟨?_,?_⟩
  · cases d;exact approved w
    exact (transformed _ _).mpr (approved w)
  have p := (same_K15 (Free.yes w) (peak w)).1
  rw [crown,Shape.decoded] at p;exact p

end
end KnotRoundTrip.Next.Spot.Ordered
