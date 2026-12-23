import TwinSided

/-! Two named positive addresses at the centre. The middle CNF accepts
the empty assignment. Its first control bit may or may not be attainable.
Neither arm tests the answer in order to print the new plate. -/
namespace KnotRoundTrip.Next.Twin
open Complexity Complexity.SAT BarrierRoundTrip
open Thread (candidate best)
open Stars (W)
open scoped Classical
noncomputable section
variable {m w : W} {φ : CNF}

theorem unchanged (h : φ.Is3CNF) (n : ℕ) : (CNF.to3Aux n φ).1=φ := by
  induction φ generalizing n with
  | nil => rfl
  | cons c t ih =>
    obtain ⟨l,u⟩ := CNF.is3CNF_cons.mp h
    obtain _|⟨a,_|⟨b,_|⟨d,u'⟩⟩⟩ := c
    · simp at l
    · simp at l
    · simp at l
    have done : u'=[] := by simpa using l
    subst u'
    rw [CNF.to3Aux]
    dsimp only
    rw [ih u]
    simp only [Clause.to3CNF,List.cons_append,List.nil_append]

theorem direct (e : m=φ.encode) (h : φ.Is3CNF) : ThreeSAT.reduction m=φ.encode := by
  rw [e,ThreeSAT.reduction,CNF.decode?_encode]
  dsimp only
  rw [unchanged h]

theorem from_empty (t : ThreeSAT.Witness m []) :
    ∃ φ, m=φ.encode ∧ φ.Is3CNF ∧ CNF.eval [] φ=true := by
  obtain ⟨φ,e,_,v⟩ := t.1
  exact ⟨φ,e,(ThreeSAT.Syntax.encode_mem_language_iff _).mp (e ▸ t.2),v⟩

def ticket (m : W) (i : Bool) :=
  Shape.encode (Shores.span (text m false)) [i,true]
theorem ticket_at (m : W) (i j : Bool) :
    ticket m i=Shape.encode (Shores.span (text m j)) [i,true] := by
  rw [ticket,common_length m false j]
theorem ticket_fp (i : Bool) : (fun m => ticket m i)∈FP := by
  have p := Carrier.address_fp (quick false) (constFn_mem_FP [i,true])
  exact p

theorem carry (t : ThreeSAT.Witness m []) (i j : Bool) (p : i=true → j=true) :
    ThreeSAT.Witness (text m j) [i,true] := by
  obtain ⟨φ,e,h,w⟩ := from_empty t
  refine (check (direct e h) h j _).mpr ⟨by simp [size],?_,rfl,p⟩
  exact (CNF.eval_mapVar_eq [i,true] [] _ φ (fun _ _ _ _ => rfl)).trans w

theorem present (t : ThreeSAT.Witness m []) (i j : Bool) (p : i=true → j=true) :
    candidate (text m j) (ticket m i) ∧ Sign.normal (text m j) (ticket m i) ∧
    ticket m i≠Register.origin (text m j) ∧
    ThreeSAT.Witness (text m j) (Shores.payload (ticket m i)) := by
  have y := carry t i j p
  have z : candidate (text m j) (ticket m i) := by rw [ticket_at m i j];exact Shape.accepted y
  refine ⟨z,⟨z,.inr ?_⟩,?_,?_⟩
  · rw [z.1,ticket_at m i j,Shape.decoded]
  · intro e
    have on' : Shores.side (ticket m i)=true := rfl
    rw [e,Register.origin,Shores.repeated_side] at on';contradiction
  rw [ticket,Shape.decoded];exact y

theorem descendant (t : ThreeSAT.Witness m []) {i : Bool} {x : W}
    (v : ThreeSAT.Witness (text m i) (i::true::true::x)) : Guard.first m := by
  obtain ⟨φ,e,h,_⟩ := from_empty t
  have u := ((check (direct e h) h _ _).mp v).2.1
  have f : CNF.eval (true::x) φ=true :=
    (CNF.eval_mapVar_eq (i::true::true::x) (true::x) (·+2) φ (fun _ _ _ _ => rfl)).symm.trans u
  refine ⟨(true::x).take (m.length+1),⟨⟨φ,e,List.length_take_le _ _,?_⟩,t.2⟩,rfl⟩
  exact (CNF.eval_take _ _ _ (show φ.maxVar<m.length+1 by
    rw [e];exact Nat.lt_succ_of_le (CNF.maxVar_le_encode_length _))).trans f

theorem activation (t : ThreeSAT.Witness m []) (hit : Guard.first m) (i : Bool) :
    ∃ x, ThreeSAT.Witness (text m i) (i::true::true::x) := by
  obtain ⟨φ,e,h,_⟩ := from_empty t
  obtain ⟨w,⟨⟨ψ,u,l,v⟩,_⟩,on'⟩ := hit
  have a := CNF.encode_injective (e.symm.trans u)
  subst ψ
  cases w with
  | nil => contradiction
  | cons w x =>
    change w=true at on';subst w
    have eq := direct e h
    refine ⟨x,(check eq h _ _).mpr ⟨?_,?_,rfl,fun a => a⟩⟩
    · have r := stretch φ
      rw [List.length_cons,e] at l
      rw [List.length_cons,List.length_cons,List.length_cons,size,core,eq,
          CodeWindows.shift_formula];omega
    exact (CNF.eval_mapVar_eq _ (true::x) _ φ (fun _ _ _ _ => rfl)).trans v

end
end KnotRoundTrip.Next.Twin
