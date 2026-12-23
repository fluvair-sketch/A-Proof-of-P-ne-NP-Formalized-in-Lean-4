import NameSwap

/-! Satisfiability and the leading bit are checked independently.
The leading bit can be coNP-informative while the entire decision
continues to agree with the P question for every middle word. -/
namespace KnotRoundTrip.Next.NameSwap
open Complexity Complexity.SAT BarrierRoundTrip
open Elevator.Middle
open TapeCuts (skip)
open scoped Classical
noncomputable section

def glue (s : Bool) (x : W) (β γ : TotalAssignment) : TotalAssignment :=
  fun i => if i=0 then s && β 0 else if i=1 then !s && β 0 else
    if i<off x then β (i-2) else γ (i-off x)

theorem rest (s : Bool) (x : W) (β γ : TotalAssignment) :
    skip (off x) (glue s x β γ)=γ := by
  funext i
  have h : 3≤off x := by unfold off;omega
  simp only [skip,glue,ite_eq_right (show i+off x≠0 by omega),
    ite_eq_right (show i+off x≠1 by omega),ite_eq_right (show ¬i+off x<off x by omega),
    Nat.add_sub_cancel]

theorem inner (s : Bool) (x : W) (β γ : TotalAssignment) :
    CNF.evalTotal (skip 2 (glue s x β γ)) (pivot x)=CNF.evalTotal β (pivot x) := by
  apply CNF.evalTotal_eq_of_agree_internal
  intro c a l b
  have le := ((Clause.var_le_maxVar b).trans (CNF.clause_maxVar_le_maxVar a)).trans
    (CNF.maxVar_le_encode_length _)
  have p : l.var+2<off x := by rw [off,(pivot_spec x).1];omega
  simp only [skip,glue,ite_eq_right (show l.var+2≠0 by omega),
    ite_eq_right (show l.var+2≠1 by omega),ite_eq_left p,Nat.add_sub_cancel]

theorem join (s : Bool) (z x : W) (β γ : TotalAssignment) :
    CNF.evalTotal (glue s x β γ) (body s z x)=true ↔
    CNF.evalTotal β (pivot x)=true ∧ CNF.evalTotal γ (expand z)=true := by
  rw [evaluated,rest,inner]
  apply and_iff_right
  have h : 2<off x := by unfold off;omega
  cases s <;> simp [tap,glue,h]

theorem yes (z : W) :
    asks z ↔ ∃ γ : TotalAssignment, CNF.evalTotal γ (expand z)=true := by
  rw [←answer,ThreeSAT.encode_mem_language_iff,and_iff_right (valid z),
    CNF.satisfiable_iff_functionSatisfiable_internal]
  rfl

theorem unchanged (s : Bool) (z x : W) : text s z x∈ThreeSAT.language ↔ asks z := by
  rw [text,ThreeSAT.encode_mem_language_iff,and_iff_right (typed z x s),
    CNF.satisfiable_iff_functionSatisfiable_internal,yes]
  constructor
  · rintro ⟨α,h⟩
    exact ⟨_,((evaluated _ _ _ _).mp h).2.2⟩
  rintro ⟨γ,h⟩
  exact ⟨glue s x (Assignment.get []) γ,(join _ _ _ _ _).mpr ⟨(pivot_spec _).2.2,h⟩⟩

theorem first_total {φ : CNF} (h : φ.Is3CNF) :
    Guard.first φ.encode ↔
    ∃ α : TotalAssignment, CNF.evalTotal α φ=true ∧ α 0=true := by
  constructor
  · rintro ⟨w,⟨⟨ψ,e,_,ok⟩,_⟩,p⟩
    have q := CNF.encode_injective e
    subst ψ
    exact ⟨Assignment.get w,ok,p⟩
  rintro ⟨α,t,u⟩
  let n := φ.encode.length+1
  let w := Assignment.ofFn n α
  have e : CNF.eval w φ=true := by
    rw [←CNF.evalTotal_get_internal]
    refine Eq.trans (b:=CNF.evalTotal α φ) ?_ t
    apply CNF.evalTotal_eq_of_agree_internal
    intro c hc l hl
    exact Assignment.ofFn_get _ (Nat.lt_succ_of_le (((Clause.var_le_maxVar hl).trans
      (CNF.clause_maxVar_le_maxVar hc)).trans (CNF.maxVar_le_encode_length _)))
  exact ⟨w,⟨⟨_,rfl,(Assignment.ofFn_length _ _).le,e⟩,
    (ThreeSAT.Syntax.encode_mem_language_iff _).mpr h⟩,
    (Assignment.ofFn_get _ (show 0<n from Nat.succ_pos _)).trans u⟩

theorem wired (x : W) :
    (∃ β : TotalAssignment, CNF.evalTotal β (pivot x)=true ∧ β 0=true) ↔ x∈SAT.language := by
  rw [←first_total (pivot_spec x).2.1,←(pivot_spec x).1,Guard.depends]

theorem lead (s : Bool) (z x : W) :
    Guard.first (text s z x) ↔ s=true ∧ x∈SAT.language ∧ asks z := by
  rw [text,first_total (typed _ _ _),←wired,yes]
  constructor
  · rintro ⟨α,e,b⟩
    obtain ⟨⟨c,d⟩,p,q⟩ := (evaluated _ _ _ _).mp e
    cases s
    · exact (Bool.false_ne_true (c.symm.trans b)).elim
    exact ⟨rfl,⟨_,p,d.symm.trans b⟩,_,q⟩
  rintro ⟨rfl,⟨β,u,w⟩,γ,v⟩
  exact ⟨glue true x β γ,(join _ _ _ _ _).mpr ⟨u,v⟩,by simp [glue,w]⟩

end
end KnotRoundTrip.Next.NameSwap
