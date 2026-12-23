import AnyLocal

/-! Reconstruct all original clauses, even on inconsistent local support tables. Every clause touches a private column of its own branch. The witness used to answer the three columns of that clause therefore cannot omit that branch. -/
namespace KnotRoundTrip.Next.AnyTicket
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Shore
open scoped Classical
noncomputable section
variable {n m i j k : ℕ} {φ ψ : CNF} {a b u v : TotalAssignment} {x y z w : W}

open Scope (Request satisfied)
variable {p q : Key} {c : Clause}
theorem read_width (z : W) : Scope.readWidth (middle z)=Scope.Arity.arity (text z) :=
  Scope.recover (size z)
theorem flag (t : Scope.Probe (Scope.Arity.arity (text z))) :
    Overall.observed (middle z) (Scope.site t) true ↔ test z (Scope.forget t) := by
  rw [visible (Scope.below t),request,Scope.site]
  have e : (2*Scope.index t+1)/2=Scope.index t := by omega
  have h : (2*Scope.index t+1)%2≠0 := by omega
  simp only [h,false_and,ne_eq,not_false_eq_true,true_and,Bool.true_eq_false,false_or,
    testRow,e,Scope.decoded]

theorem delivers (h : CNF.evalTotal a (Scope.back (middle z))=true)
    (t : Scope.Probe (Scope.Arity.arity (text z))) (d : Scope.marked a t) :
    test z (Scope.forget t) := by
  apply (flag t).mp
  rw [Scope.back,ite_eq_left (asked z),Scope.checks,read_width] at h
  have f := h _ (Scope.allowed t)
  rw [Scope.piece,read_width] at f
  by_contra v
  rw [Scope.site] at v
  rw [ite_eq_right v,CNF.evalTotal,List.all_cons,List.all_nil,Bool.and_true,Scope.denied] at f
  exact f d

def query3 (a : TotalAssignment) (i j k : ℕ) : Request :=
  ((i,a i),(j,a j),(k,a k))
theorem over (h : CNF.evalTotal a (Scope.back (middle z))=true)
    (l : i<Scope.Arity.arity (text z)) (r : j<Scope.Arity.arity (text z))
    (s : k<Scope.Arity.arity (text z)) :
    test z (query3 a i j k) :=
  delivers h ((⟨i,l⟩,a i),(⟨j,r⟩,a j),(⟨k,s⟩,a k)) ⟨rfl,rfl,rfl⟩

theorem private_literal (d : c∈branch z q) :
    ∃ l∈c, 3 ≤ l.var ∧ home l.var=q := by
  obtain ⟨j,_,m⟩ := List.mem_flatMap.mp d
  simp only [block,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl
  · have f := at_cell q j (by decide : 1<4)
    exact ⟨.pos (cell q j 1),by simp,f.1,f.2.1⟩
  · have f := at_cell q j (by decide : 1<4)
    exact ⟨.negVar (cell q j 1),by simp,f.1,f.2.1⟩
  · have f := at_cell q j (by decide : 2<4)
    exact ⟨.negVar (cell q j 2),by simp,f.1,f.2.1⟩
  have f := at_cell q j (by decide : 3<4)
  exact ⟨.negVar (cell q j 3),by simp,f.1,f.2.1⟩

theorem obeys (h : partialOK z p a) (g : q≠p) (d : c∈branch z q) :
    Clause.evalTotal a c=true := by
  have k := (local_parse z (fun r => r≠p) a).mpr h.2
  exact List.all_eq_true.mp k _ (List.mem_flatMap.mpr
    ⟨q,List.mem_filter.mpr ⟨all_keys _,@decide_eq_true (q≠p) (Classical.propDecidable _) g⟩,d⟩)

theorem rebuilt (h : CNF.evalTotal a (Scope.back (middle z))=true) :
    CNF.evalTotal a (board z)=true := by
  rw [CNF.evalTotal,List.all_eq_true]
  intro c d
  obtain ⟨q,_,v⟩ := List.mem_flatMap.mp d
  obtain ⟨i,j,k,rfl⟩ := List.length_eq_three.mp (typed z _ c d)
  have cap (l) (f : l∈[i,j,k]) : l.var<Scope.Arity.arity (text z) :=
    Nat.lt_succ_of_le (((Clause.var_le_maxVar f).trans
      (CNF.clause_maxVar_le_maxVar d)).trans (CNF.maxVar_le_encode_length _))
  obtain ⟨p,g,u⟩ := over h (cap i (by simp)) (cap j (by simp)) (cap k (by simp))
  obtain ⟨w,t,r,s,f⟩ := Fourth.exists_entry u
  have ne : q≠p := by
    obtain ⟨l,m,y,r⟩ := private_literal v
    rw [←r]
    exact g _ (by simp only [List.mem_cons,List.not_mem_nil,or_false] at m
                  rcases m with rfl|rfl|rfl <;> simp [pins,query3]) y
  have b := obeys t ne v
  change Assignment.get w i.var=a i.var at r
  change Assignment.get w j.var=a j.var at s
  change Assignment.get w k.var=a k.var at f
  simp only [Clause.evalTotal,List.any_cons,Lit.evalTotal,r,s,f] at b
  exact b

theorem exact_back (z : W) : Scope.same (Scope.back (middle z)) (board z) := by
  intro a
  apply Bool.eq_iff_iff.mpr
  refine ⟨rebuilt,fun g => ?_⟩
  have s := forces ((check ..).mp g)
  rw [genuine s,Scope.Arity.reconstructed _ _,decoded];exact g

end
end KnotRoundTrip.Next.AnyTicket
