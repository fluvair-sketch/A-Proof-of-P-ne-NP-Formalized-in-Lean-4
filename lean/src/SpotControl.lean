import SpotFree
import SpotK15

/-! On every board in this infinite family 101 is *the exact*
maximizing payload in the focused presentation. The empty word
is optimal after the reversible encoding. Both are emitted from z. -/
namespace KnotRoundTrip.Next.Spot.Free
open Complexity Complexity.SAT BarrierRoundTrip
open Thread (best candidate)
open Shores (span payload)
open Elevator.Middle (W)
open TapeCuts (skip)
open scoped Classical
noncomputable section

def ticket : W := [true,false,true]
def name (z : W) := Shape.encode (span (exactTask z)) ticket
def other (z : W) := Guard.start (text z)

theorem names : name∈FP ∧ other∈FP := by
  have a := Carrier.address_fp (fast true) (constFn_mem_FP ticket)
  have b := mem_FP_comp simple_fp Guard.start_fp
  exact ⟨a,b⟩

theorem approved (w : W) : ThreeSAT.Witness (exactTask (board w)) ticket := by
  let z := board w
  have u : skip (cut z) (Assignment.get ticket)=Chambers.zero := by
    funext i
    exact Assignment.get_of_length_le ((spacer z).trans (Nat.le_add_left _ _))
  have e : project z (Assignment.get ticket)=Chambers.zero := by
    rw [project,u];funext i;simp [Chambers.trim,Chambers.zero]
  have v : CNF.evalTotal (Assignment.get ticket) (form true z)=true := by
    rw [semantics,main,NameSwap.evaluated]
    have c : data z=code w := public_data w
    have p : skip (NameSwap.off (data z)) (Assignment.get ticket)=Chambers.zero := u
    rw [p,c]
    exact ⟨⟨⟨rfl,rfl⟩,good w rfl,NameSwap.blank _⟩,fun _ => e⟩
  exact ⟨⟨_,rfl,large true z,v⟩,(ThreeSAT.Syntax.encode_mem_language_iff _).mpr (shape _ _)⟩

theorem cap (n : ℕ) (v : W) (p : Assignment.get v 0=true) (q : Assignment.get v 1=false)
    (r : Assignment.get v 2=true) (t : Assignment.get v 3=false) :
    Shape.encode n v≤Shape.encode n ticket := by
  rcases v with _|⟨a,_|⟨b,_|⟨c,v⟩⟩⟩
  · exact (Bool.false_ne_true p).elim
  · exact (Bool.false_ne_true r).elim
  · exact (Bool.false_ne_true r).elim
  change a=true at p
  change b=false at q
  change c=true at r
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

theorem peak (w : W) : best (exactTask (board w)) (name (board w)) := by
  let z := board w
  let x := exactTask z
  obtain ⟨a,t,_⟩ := Thread.max_unique x
  have u := approved w
  have yes : x∈ThreeSAT.language := (ThreeSAT.mem_language_iff_witness _).mpr ⟨_,u⟩
  obtain ⟨_,v,c⟩ := Twin.canonical t yes
  let α := Assignment.get (payload a)
  have h : α 2=true := ((flag (z:=z) t).mpr (Free.yes w)).2
  have ok : CNF.evalTotal α (form true z)=true := ((Inside.Channel.truth (shape _ _) _).mp v).2
  obtain ⟨⟨b,l⟩,p,_⟩ := (NameSwap.evaluated true z (data z) α).mp
    ((semantics _ _ _).mp ok).1
  have d : data z=code w := public_data w
  rw [d] at p
  have f : α 3=false := forced w (a:=skip 2 α) h p
  have m : a≤name z := c.trans_le (cap _ _ (l.trans h) b h f)
  have e : a=name z := le_antisymm m (t.2 _ (Shape.accepted u))
  exact e ▸ t

theorem other_peak (w : W) : best (text (board w)) (other (board w)) := by
  let z := board w
  have ok := (same_answer true z []).mpr (positive true (code w)).2
  have no : ¬Guard.first (text z) := by
    rintro ⟨v,t,l⟩
    have e := ((Inside.Channel.truth (typed z) _).mp t).2
    rw [←CNF.evalTotal_get_internal,plain,Pinned.eval_append,Bool.and_eq_true,front] at e
    exact Bool.false_ne_true (e.1.1.symm.trans l)
  exact ⟨Shape.accepted ok,fun _ v => Guard.lower no v⟩

end
end KnotRoundTrip.Next.Spot.Free
