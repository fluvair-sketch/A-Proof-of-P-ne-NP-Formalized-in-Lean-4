import CirclesBoard

/-! The actual high strata carry every binary label. A corner
above X=Y=1 satisfies all the comparison clauses. -/
namespace KnotRoundTrip.Next.Overall.Circles
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Chambers (vertex width)
open Chambers.Geo (Space cube draw unit corner)
open Thread (candidate Built Public)
open Shores (span payload)
open Plain (price sound discarded)
open Flags (co corner_of)
open Expand (emit inside join core challenge)
open Fold (trigger L datum target localAt)
open Fold.Leaf (canonical publicBoard ending)
open unitInterval
open scoped Classical ContinuousMap
noncomputable section
variable {z x y w v : W} {a b : TotalAssignment} {i j m n : ℕ} {d : Bool} {p q : Space}

abbrev Label (m : ℕ) := Fin m → Bool

theorem bond_iff (j : ℕ) (a : TotalAssignment) :
    CNF.evalTotal a (bond j)=true ↔ a (node j)=a (node j+1) := by
  simp only [bond,CNF.evalTotal,Clause.evalTotal,Lit.evalTotal,Lit.pos,Lit.negVar,
    List.all_cons,List.all_nil,List.any_cons,List.any_nil]
  cases a (node j) <;> cases a (node j+1) <;> decide
theorem same (m : ℕ) (a : TotalAssignment) :
    CNF.evalTotal a (graph m)=true ↔ ∀ j<m, a (node j)=a (node j+1) := by
  induction m with
  | zero => simp [graph,CNF.evalTotal]
  | succ m ih =>
    rw [graph,Pinned.eval_append,Bool.and_eq_true,bond_iff,ih]
    constructor
    · rintro ⟨h,k⟩ j l
      rcases (Nat.le_of_lt_succ l).eq_or_lt with r|r
      · rw [r];exact k
      exact h _ r
    exact fun h => ⟨fun _ l => h _ (by omega),h m (Nat.lt_succ_self _)⟩

theorem matrix_iff (m : ℕ) (d : Bool) (a : TotalAssignment) :
    CNF.evalTotal a (matrix m d)=true ↔
    (∀ j<m, a (node j)=a (node j+1)) ∧ a 0=true ∧ d=true := by
  rw [matrix,Pinned.eval_append,Bool.and_eq_true,same]
  refine and_congr_right fun _ => ?_
  simp only [Fold.Row.formula,Fold.Row.initial,Fold.Row.unitC,Fold.Row.endC,Elevator.Middle.clause,
    List.replicate_succ,List.replicate_zero,List.singleton_append,CNF.evalTotal,
    Clause.evalTotal,Lit.evalTotal,List.any_cons,List.any_nil,List.all_cons,List.all_nil]
  cases a 0 <;> cases d <;> decide

def seed (s : Label m) : TotalAssignment :=
  fun i => if i=0 then true else if h : (i-1)/2<m then s ⟨(i-1)/2,h⟩ else false
theorem named (s : Label m) (j : Fin m) :
    seed s (node j)=s j ∧ seed s (node j+1)=s j := by
  have h : (node j-1)/2=j.val := by unfold node;omega
  have t : (node j+1-1)/2=j.val := by unfold node;omega
  simp only [seed,ite_eq_right (by unfold node;omega : node j≠0),
    ite_eq_right (by omega : node j+1≠0),h,t,dite_eq_left j.isLt,and_self]
theorem solves (s : Label m) : CNF.evalTotal (seed s) (matrix m true)=true :=
  (matrix_iff _ _ _).mpr ⟨fun j h =>
    (named s ⟨j,h⟩).1.trans (named s ⟨j,h⟩).2.symm,rfl,rfl⟩
theorem transition (m : ℕ) (d : Bool) : trigger (panel m d) ↔ d=true := by
  rw [trigger,and_iff_right (clean_at _ _),readout,CNFSAT.encode_mem_language_iff,
    CNF.satisfiable_iff_functionSatisfiable_internal]
  exact ⟨fun ⟨_,p⟩ => ((matrix_iff _ _ _).mp p).2.2,
    by rintro rfl;exact ⟨_,solves (m:=m) (fun _ => true)⟩⟩

theorem present (t : i<m) :
    ∃ c∈graph m, Lit.negVar (node i)∈c := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [graph]
    rcases (Nat.le_of_lt_succ t).eq_or_lt with h|h
    · subst i;exact ⟨_,List.mem_append_right _ List.mem_cons_self,List.mem_cons_self⟩
    obtain ⟨c,u,q⟩ := ih h
    exact ⟨c,List.mem_append_left _ u,q⟩
theorem challenge_bound (j : Fin m) :
    node j+6<Expand.start (challenge (panel m true)) := by
  rw [recover]
  obtain ⟨c,h,t⟩ := present j.isLt
  exact Cap.large (matrix m true) c (List.mem_append_left _ h) _ t

theorem bound (z : W) : N z+N z+6<L z := by
  let c : Clause := [Lit.pos 3,Lit.pos 4,Lit.pos 4]
  have e : c∈Expand.piece false z :=
    List.mem_append_right _ (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have h : Clause.mapVar (·+N z) c∈Expand.form false z := List.mem_append_right _
    (List.mem_append_left _ (List.mem_map.mpr ⟨_,e,rfl⟩))
  have r : (Clause.mapVar (·+N z) c).encode.length≤(emit false z).length := by
    obtain ⟨u,t,v⟩ := List.append_of_mem h
    rw [emit,v,CNF.encode_append,CNF.encode_cons,List.length_append,List.length_append,List.length_append]
    omega
  simp only [c,Clause.length_encode,Clause.mapVar,List.map_cons,List.map_nil,List.foldr_cons,
    List.foldr_nil,Lit.encodeRaw_length,Lit.mapVar,Lit.pos] at r
  change N z+N z+6<(emit false z).length+1
  omega

theorem room (j : Fin m) : pos m j<L (panel m true) := by
  have u := bound (panel m true)
  rw [count] at u
  have h : node j<size m := by
    unfold node size
    have := j.isLt
    nlinarith
  unfold pos;omega
end
end KnotRoundTrip.Next.Overall.Circles
