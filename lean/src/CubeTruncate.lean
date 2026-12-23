import NameKnot

/-! Prefix deletion retracts the entire control chamber. We prove this
on the actual split exact-3 formula: when a fresh variable is erased,
the negative occurrence becomes true and the positive occurrence is
protected by the false guard. No assumption about encoded addresses. -/
namespace KnotRoundTrip.Next.Chambers
open Complexity Complexity.SAT BarrierRoundTrip
open Guard (pin prepend guarded counter out)
open NameSwap (pivot pivot_spec)
open scoped Classical
noncomputable section

def trim (k : ℕ) (a : TotalAssignment) : TotalAssignment :=
  fun i => if i<k then a i else false

def down (φ : CNF) (a : TotalAssignment) :=
  ∀ k, CNF.evalTotal (trim k a) φ=true
def fresh (φ : CNF) (j : ℕ) := ∀ c∈φ, ∀ l∈c, l.var<j

theorem first (k : ℕ) {a : TotalAssignment} (h : a 0=false) :
    trim k a 0=false := by simp [trim,h]

theorem split {c : Clause} (len : c.length=3) (j : ℕ)
    (bound : ∀ l∈prepend c, l.var<j)
    {a : TotalAssignment} (z : a 0=false)
    (p : CNF.evalTotal a ((prepend c).to3CNF j)=true) :
    down ((prepend c).to3CNF j) a := by
  obtain _|⟨b,c⟩ := c
  · simp at len
  obtain _|⟨u,c⟩ := c
  · simp at len
  obtain _|⟨v,c⟩ := c
  · simp at len
  have e : c=[] := by simpa using len
  subst c
  let f := fun i : ℕ => i+1
  have ub : (u.mapVar f).var<j := bound _ (by simp [prepend,Clause.mapVar,f])
  have vb : (v.mapVar f).var<j := bound _ (by simp [prepend,Clause.mapVar,f])
  intro k
  have t := first k z
  simp only [prepend,Clause.mapVar,List.map_cons,List.map_nil,Clause.to3CNF,
    CNF.evalTotal,Clause.evalTotal,List.all_cons,List.all_nil,List.any_cons,List.any_nil,
    pin,Lit.evalTotal_negVar_internal,Lit.evalTotal_pos_internal,z,t,Bool.not_false,
    Bool.true_or,Bool.true_and,Bool.and_true,Bool.or_false] at p ⊢
  by_cases q : j<k
  · have h (l : Lit) (b : (l.mapVar f).var<j) :
        Lit.evalTotal (trim k a) (l.mapVar f)=Lit.evalTotal a (l.mapVar f) :=
      Lit.evalTotal_eq_of_agree_internal _ (ite_eq_left (b.trans q))
    change ((!trim k a j) || (Lit.evalTotal (trim k a) (u.mapVar f) ||
      Lit.evalTotal (trim k a) (v.mapVar f)))=true
    rw [h _ ub,h _ vb,show trim k a j=a j from ite_eq_left q]
    exact p
  rw [show trim k a j=false from ite_eq_right q];rfl

theorem split_all {φ : CNF} (shape : φ.Is3CNF) {j : ℕ} (bound : fresh (guarded φ) j)
    {a : TotalAssignment} (z : a 0=false)
    (p : CNF.evalTotal a (CNF.to3Aux j (guarded φ)).1=true) :
    down (CNF.to3Aux j (guarded φ)).1 a := by
  induction φ generalizing j with
  | nil =>
    intro k
    simp only [guarded,List.map_nil,List.nil_append,List.append_nil,Guard.tail,CNF.to3Aux,Clause.to3CNF,
      CNF.evalTotal,Clause.evalTotal,List.all_cons,List.all_nil,List.any_cons,List.any_nil,
      pin,Lit.evalTotal_negVar_internal,first k z];rfl
  | cons c t ih =>
    have h := CNF.is3CNF_cons.mp shape
    have b : ∀ l∈prepend c, l.var<j := bound _ List.mem_cons_self
    have d : fresh (guarded t) (j+(prepend c).tseitinFreshCount) :=
      fun r v l m => (bound _ (List.mem_cons_of_mem _ v) _ m).trans_le (Nat.le_add_right _ _)
    change CNF.evalTotal _ (CNF.to3Aux j (prepend c::guarded t)).1=true at p
    rw [CNF.to3Aux] at p
    dsimp only at p
    rw [Pinned.eval_append,Bool.and_eq_true] at p
    intro k
    change CNF.evalTotal _ (CNF.to3Aux j (prepend c::guarded t)).1=true
    rw [CNF.to3Aux];dsimp only
    rw [Pinned.eval_append,Bool.and_eq_true]
    exact ⟨split h.1 j b z p.1 k,ih h.2 d p.2 k⟩

theorem pivot_down (x : List Bool) {a : TotalAssignment} (z : a 0=false)
    (p : CNF.evalTotal a (pivot x)=true) : down (pivot x) a := by
  obtain ⟨φ,e,h⟩ := Lift.canonical x
  have m := CNF.encode_injective ((pivot_spec x).1.symm.trans (Guard.exact e))
  rw [m] at p ⊢
  have b : fresh (guarded φ) (counter φ) := by
    intro c hc l hl
    exact Nat.lt_succ_of_le (((Clause.var_le_maxVar hl).trans
      (CNF.clause_maxVar_le_maxVar hc)).trans (CNF.maxVar_le_encode_length _))
  exact split_all h b z p

end
end KnotRoundTrip.Next.Chambers
