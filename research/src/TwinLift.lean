import TwinTruth
import PairOrder

/-! Lift and recover actual variable-length witnesses from the centre.
The available tail grows with the printed board. The extra variables
are free, but a prematurely ended string cannot just be filled with ones. -/
namespace KnotRoundTrip.Next.Twin
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Shores (span payload)
open scoped Classical
noncomputable section
variable {m w : W}

def centre (m : W) := ThreeSAT.reduction m
def room (m : W) := (centre m).length+1
def extra (m : W) := size m+1-(room m+2)
def grow (m : W) (i : Bool) (v : W) := i::true::Resize.up (room m) (extra m) v
def promote (m : W) (i : Bool) (a : W) :=
  Shape.encode (span (text m false)) (grow m i (payload a))
def restoreTicket (m : W) (a : W) :=
  Shape.encode (span (centre m)) (((payload a).drop 2).take (room m))

theorem capacity (m : W) : size m+1=room m+extra m+2 := by
  obtain ⟨φ,e,_⟩ := Lift.canonical m
  have a := stretch φ
  unfold extra room centre size core
  rw [e,CodeWindows.shift_formula];omega

theorem old (w : W) {n : ℕ} (h : w.length≤n) (r : ℕ) :
    (Resize.up n r w).take n=w := by
  unfold Resize.up
  split
  · rename_i p;rw [←p,List.take_left]
  exact List.take_of_length_le h

theorem grow_size (m : W) {w : W} (h : w.length≤room m) :
    (Resize.up (room m) (extra m) w).length≤room m+extra m := by
  unfold Resize.up
  split
  · rw [List.length_append,List.length_replicate];omega
  omega

theorem rise (t : ThreeSAT.Witness (centre m) w) (i : Bool) :
    ThreeSAT.Witness (text m i) (grow m i w) := by
  obtain ⟨φ,e,h⟩ := Lift.canonical m
  obtain ⟨ψ,r,l,p⟩ := t.1
  have f := CNF.encode_injective (e.symm.trans r)
  subst ψ
  have low : w.length≤room m := l
  let v := Resize.up (room m) (extra m) w
  have enough : φ.maxVar<room m := by
    rw [room,centre,e];exact Nat.lt_succ_of_le (CNF.maxVar_le_encode_length _)
  have a := CNF.eval_take v φ _ enough
  rw [show v.take (room m)=w from old _ low _,p] at a
  refine (check e h i _).mpr ⟨?_,?_,rfl,fun z => z⟩
  · rw [capacity,grow,List.length_cons,List.length_cons]
    exact Nat.add_le_add_right (grow_size m low) 2
  exact (CNF.eval_mapVar_eq _ v _ φ (fun _ _ _ _ => rfl)).trans a.symm

theorem falls {b i : Bool} {w : W}
    (t : ThreeSAT.Witness (text m i) (b::true::w)) :
    ThreeSAT.Witness (centre m) (w.take (room m)) ∧ w.length≤room m+extra m ∧
    (b=true → i=true) := by
  obtain ⟨φ,e,h⟩ := Lift.canonical m
  obtain ⟨l,q,_,u⟩ := (check e h i _).mp t
  rw [List.length_cons,List.length_cons,capacity] at l
  have v : CNF.eval w φ=true :=
    (CNF.eval_mapVar_eq (b::true::w) w (·+2) φ (fun _ _ _ _ => rfl)).symm.trans q
  have enough : φ.maxVar<room m := by
    rw [room,centre,e];exact Nat.lt_succ_of_le (CNF.maxVar_le_encode_length _)
  have syntax' : centre m∈ThreeSAT.Syntax.language := by
    rw [centre,e,ThreeSAT.Syntax.encode_mem_language_iff];exact h
  exact ⟨⟨⟨φ,e,List.length_take_le _ _,(CNF.eval_take w φ _ enough).trans v⟩,syntax'⟩,
    by omega,u⟩

theorem split_payload {i : Bool} (t : ThreeSAT.Witness (text m i) w) :
    ∃ b u, w=b::true::u := by
  obtain ⟨φ,e,h⟩ := Lift.canonical m
  have bit := ((check e h i w).mp t).2.2.1
  obtain _|⟨b,_|⟨c,u⟩⟩ := w
  · exact (Bool.false_ne_true bit).elim
  · exact (Bool.false_ne_true bit).elim
  change c=true at bit
  subst c;exact ⟨b,u,rfl⟩

theorem display (m : W) (i j : Bool) (a : W) :
    promote m i a=Shape.encode (span (text m j)) (grow m i (payload a)) := by
  simp only [promote,span,length]

theorem promoted {a : W} (t : ThreeSAT.Witness (centre m) (payload a)) (i : Bool) :
    Thread.candidate (text m i) (promote m i a) := by
  rw [display m i i];exact Shape.accepted (rise t i)

theorem recover {a : W} (canonical : a=Shape.encode (span (centre m)) (payload a))
    (l : (payload a).length≤room m) (i : Bool) :
    restoreTicket m (promote m i a)=a := by
  rw [restoreTicket,promote,Shape.decoded,grow,List.drop_succ_cons,List.drop_succ_cons,
    List.drop_zero,old _ l];exact canonical.symm

theorem branch (m a : W) (i : Bool) : Assignment.get (payload (promote m i a)) 0=i := by
  rw [promote,Shape.decoded];rfl
end
end KnotRoundTrip.Next.Twin
