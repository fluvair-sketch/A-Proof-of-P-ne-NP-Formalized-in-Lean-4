import WholeRange

/-! The two ends of each long clause are OLD control variables in
the same local 3-CNF. All auxiliary coordinates have a zero and a
one realization whether or not the internal challenge has a solution.
No field is carried around recompression. -/
namespace KnotRoundTrip.Next.Overall
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Elevator.Middle (board jobs col asks)
open scoped Classical
noncomputable section
variable {x y z w v : W} {i j k n : ℕ} {a : TotalAssignment} {d b : Bool}

namespace Expand
variable {φ : CNF}
open TapeCuts (skip)

def challenge (z : W) := Elevator.Screen.base (col false z)
theorem problem (z : W) : (challenge z).Satisfiable ↔ col false z∈SAT.language :=
  Elevator.Screen.holds _
theorem typed (z : W) : (challenge z).Is3CNF :=
  (Lift.canonical (col false z)).choose_spec.2
theorem challenge_fp : (fun z => (challenge z).encode)∈FP := by
  have v := mem_FP_comp (Elevator.Middle.col_fp false) ThreeSAT.reduction_mem_FP
  exact mem_FP_of_eq v (fun _ => Elevator.Screen.encode _)

def left := Lit.negVar 3
def right := Lit.negVar 2
def guard (c : Clause) : Clause := left::(c.mapVar (·+6)++[right])
def family (φ : CNF) : CNF := φ.map guard
def start (φ : CNF) := max 6 ((family φ).encode.length+1)
def core (φ : CNF) := (CNF.to3Aux (start φ) (family φ)).1

theorem guard_test (c : Clause) (a : TotalAssignment) :
    Clause.evalTotal a (guard c)=true ↔
      (a 3=true → a 2=true → Clause.evalTotal (skip 6 a) c=true) := by
  simp only [guard,left,right,Clause.evalTotal,List.any_cons,List.any_append,List.any_nil,
    Lit.evalTotal_negVar_internal,Clause.mapVar,List.any_map]
  change (!a 3 || (c.any (Lit.evalTotal (skip 6 a)) || (!a 2 || false)))=true ↔ _
  cases a 3 <;> cases a 2 <;> cases c.any (Lit.evalTotal (skip 6 a)) <;> decide
theorem test (φ : CNF) (a : TotalAssignment) :
    CNF.evalTotal a (family φ)=true ↔
      (a 3=true → a 2=true → CNF.evalTotal (skip 6 a) φ=true) := by
  simp only [family,CNF.evalTotal,List.all_map,List.all_eq_true,Function.comp_apply,guard_test]
  exact ⟨fun t p q c u => t c u p q,fun t c u p q => t p q c u⟩
theorem honest (h : CNF.evalTotal a (core φ)=true) (p : a 3=true) (q : a 2=true) :
    φ.Satisfiable := by
  have v := CNF.evalTotal_to3Aux_sound_internal a (start φ) (family φ) h
  exact (CNF.satisfiable_iff_functionSatisfiable_internal _).mpr ⟨_,(test _ _).mp v p q⟩

theorem yes (h : φ.Satisfiable) :
    ∃ a, CNF.evalTotal a (core φ)=true ∧ a 3=true ∧ a 2=true := by
  obtain ⟨u,k⟩ := (CNF.satisfiable_iff_functionSatisfiable_internal _).mp h
  let b := fun i : ℕ => if i<6 then true else u (i-6)
  have t : skip 6 b=u := by funext i;simp [skip,b]
  have r : CNF.evalTotal b (family φ)=true := (test _ _).mpr fun _ _ => t.symm ▸ k
  have f : ∀ c∈family φ, ∀ l∈c, Lit.var l<start φ := by
    intro c w l d
    have n := ((Clause.var_le_maxVar d).trans (CNF.clause_maxVar_le_maxVar w)).trans
      (CNF.maxVar_le_encode_length _)
    unfold start;omega
  obtain ⟨a,e,q⟩ := CNF.exists_evalTotal_to3Aux_internal _ _ b f r
  exact ⟨_,q,e 3 (by unfold start;omega),e 2 (by unfold start;omega)⟩

theorem clause (p q r : Lit) (n : ℕ) : Clause.to3CNF n (guard [p,q,r])=
    [[left,p.mapVar (·+6),Lit.pos n],
     [Lit.negVar n,q.mapVar (·+6),Lit.pos (n+1)],
     [Lit.negVar (n+1),r.mapVar (·+6),right]] := by
  simp [guard,Clause.mapVar,Clause.to3CNF]
theorem split (φ : CNF) (p q r : Lit) (n : ℕ) (a : TotalAssignment) :
    CNF.evalTotal a (CNF.to3Aux n (family ([p,q,r]::φ))).1=true ↔
    (a 3=false ∨ Lit.evalTotal a (p.mapVar (·+6))=true ∨ a n=true) ∧
    (a n=false ∨ Lit.evalTotal a (q.mapVar (·+6))=true ∨ a (n+1)=true) ∧
    (a (n+1)=false ∨ Lit.evalTotal a (r.mapVar (·+6))=true ∨ a 2=false) ∧
    CNF.evalTotal a (CNF.to3Aux (n+2) (family φ)).1=true := by
  change CNF.evalTotal a (CNF.to3Aux n (guard [p,q,r]::family φ)).1=true ↔ _
  have d : (guard [p,q,r]).tseitinFreshCount=2 := rfl
  rw [CNF.to3Aux,d,clause,Pinned.eval_append,Bool.and_eq_true]
  simp [CNF.evalTotal,Clause.evalTotal,left,right,and_assoc]

theorem zero_tail (h : φ.Is3CNF) (l : 6≤n) (q : a 3=false) (k : ∀ i, n≤ i → a i=false) :
    CNF.evalTotal a (CNF.to3Aux n (family φ)).1=true := by
  induction φ generalizing n with
  | nil => rfl
  | cons c φ ih =>
    obtain ⟨v,w⟩ := CNF.is3CNF_cons.mp h
    rcases c with _|⟨p,_|⟨s,_|⟨t,y⟩⟩⟩
    · simp at v
    · simp at v
    · simp at v
    obtain rfl : y=[] := List.length_eq_zero_iff.mp (by simpa using v)
    exact (split _ _ _ _ _ _).mpr ⟨.inl q,.inl (k _ le_rfl),.inl (k _ (by omega)),
      ih w (by omega) (fun _ p => k _ (by omega))⟩

theorem one_tail (h : φ.Is3CNF) (l : 6≤n) (q : a 2=false) (k : ∀ i, n≤ i → a i=true) :
    CNF.evalTotal a (CNF.to3Aux n (family φ)).1=true := by
  induction φ generalizing n with
  | nil => rfl
  | cons c φ ih =>
    obtain ⟨v,w⟩ := CNF.is3CNF_cons.mp h
    rcases c with _|⟨p,_|⟨s,_|⟨t,y⟩⟩⟩
    · simp at v
    · simp at v
    · simp at v
    obtain rfl : y=[] := List.length_eq_zero_iff.mp (by simpa using v)
    exact (split _ _ _ _ _ _).mpr ⟨.inr (.inr (k _ le_rfl)),.inr (.inr (k _ (by omega))),
      .inr (.inr q),ih w (by omega) (fun _ p => k _ (by omega))⟩
end Expand
end
end KnotRoundTrip.Next.Overall
