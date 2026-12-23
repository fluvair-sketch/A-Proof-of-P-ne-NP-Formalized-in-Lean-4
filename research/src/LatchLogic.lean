import LatchCNF

/-! Exact Boolean semantics. Reading the first bit at zero always
recovers the old body. The first bit may be raised only at an
actual old solution satisfying the local edge tests. -/
namespace KnotRoundTrip.Next.Latch
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Thread (candidate best ports Built Public)
open Flags (Graph startAt site wire)
open Spot.Free (board)
open Seam (post endAt)
open Shores (span payload)
open Chambers (width vertex trim)
open Chambers.Geo (Space cube corner)
open unitInterval
open scoped Classical ContinuousMap
noncomputable section
variable {G : Graph} {d : Bool} {w z x v : W} {a b : TotalAssignment} {i j : ℕ}

theorem freeze (z : W) (a : TotalAssignment) :
    CNF.evalTotal a (blank z)=true ↔ (a 0=true → ∀ i, 3 ≤ i → i<startAt z → a i=false) := by
  have b (j) : Clause.evalTotal a (require (Lit.negVar (j+3)))=true ↔
      (a 0=true → a (j+3)=false) := by
    simp only [require,Clause.evalTotal,List.any_cons,List.any_nil,Lit.evalTotal_negVar_internal]
    cases a 0 <;> cases a (j+3) <;> decide
  simp only [blank,CNF.evalTotal,List.all_map,List.all_eq_true,Function.comp_apply,List.mem_range,b]
  constructor
  · intro h e i l t
    rw [←Nat.sub_add_cancel l]
    exact h _ (by omega) e
  exact fun h j l e => h e _ (by omega) (by omega)

theorem singleton (G : Graph) (z : W) (a : TotalAssignment) :
    CNF.evalTotal a (pairs G z)=true ↔ (a 0=true → onlyOne G z a) := by
  simp only [pairs,CNF.evalTotal,List.all_eq_true,List.mem_flatMap,List.mem_map,List.mem_range]
  constructor
  · intro h t i p u j q v
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
    obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero q.ne'
    have k := (ordered z a l r).mp (h _ ⟨l,by omega,r,by omega,rfl⟩) t
    exact fun e f => congrArg Nat.succ (k e f)
  rintro h c ⟨i,u,j,v,rfl⟩
  exact (ordered _ _ _ _).mpr fun t p q =>
    Nat.succ.inj (h t _ (by omega) (by omega) _ (by omega) (by omega) p q)

theorem active (G : Graph) (z : W) (a : TotalAssignment) :
    CNF.evalTotal a (constraints G z)=true ↔ (a 0=true → signal G z a) := by
  simp only [constraints,Pinned.eval_append,Bool.and_eq_true,enabled,freeze,singleton,
    signal,imp_and]

def head (a : TotalAssignment) := Function.update a 0 true
@[simp] theorem first (a : TotalAssignment) : head a 0=true := Function.update_self _ _ _
theorem later (a : TotalAssignment) (h : 0 < i) : head a i=a i := Function.update_of_ne h.ne' _ _

theorem stays (e : ∀ i, 0 < i → a i=b i) (G : Graph) (z : W) (d : Bool) :
    CNF.evalTotal a (body G d z)=true ↔ CNF.evalTotal b (body G d z)=true := by
  have f : CNF.evalTotal a (Flags.gadget G z)=CNF.evalTotal b (Flags.gadget G z) := by
    have u (j) : a (wire G z j)=b (wire G z j) := e _ (by
      have := (Flags.before G z).1
      unfold wire
      split <;> omega)
    have v (j) : a (site z j)=b (site z j) := e _ ((Nat.zero_lt_succ 2).trans (Flags.row_index _ _).1)
    have k (j) : Lit.evalTotal a (Flags.lit z j)=Lit.evalTotal b (Flags.lit z j) := by
      simp [Flags.lit,Lit.evalTotal,v]
    apply Bool.eq_iff_iff.mpr
    rw [CNF.evalTotal,CNF.evalTotal,List.all_eq_true,List.all_eq_true]
    refine forall_congr' fun c => imp_congr_right fun p => ?_
    rcases List.mem_cons.mp p with rfl|m
    · simp [Flags.terminal,Clause.evalTotal,List.replicate_succ,u]
    rcases List.mem_append.mp m with l|l
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp l
      simp [Flags.rule,Clause.evalTotal,u,k]
    obtain ⟨i,_,t⟩ := List.mem_flatMap.mp l
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp t
    simp only [Flags.check,Clause.evalTotal,List.any_cons,List.any_nil,Lit.evalTotal_neg_internal,k]
    split <;> simp [k]
  have h : CNF.evalTotal a (Seam.extra G d z)=CNF.evalTotal b (Seam.extra G d z) := by
    apply CNF.evalTotal_eq_of_agree_internal
    intro c p l t
    apply e
    have r := (Seam.far G z).1
    have s := (Flags.before G z).1
    rcases List.mem_cons.mp p with rfl|m
    · simp [Seam.force] at t
      rcases t with rfl|rfl <;> simp [Lit.pos] <;> omega
    rcases List.mem_cons.mp m with rfl|m
    · simp [Seam.lengthen] at t
      rcases t with rfl|rfl <;> simp [Lit.pos,endAt] <;> omega
    obtain ⟨i,_,g⟩ := List.mem_flatMap.mp m
    simp [Seam.guards] at g
    rcases g with rfl|rfl <;> simp [Seam.watch] at t <;>
      rcases t with rfl|rfl|rfl <;> simp [Lit.negVar,Lit.pos,site,wire] <;> omega
  simp only [body,Pinned.eval_append,Bool.and_eq_true,f,h,
    Spot.Ordered.tail (a:=a) (b:=b) (fun i u => e _ (by omega)) z]

theorem header (a : TotalAssignment) : CNF.evalTotal a front=true ↔ a 1=true := by
  simp [front,CNF.evalTotal,Clause.evalTotal]
theorem logic (G : Graph) (z : W) (d : Bool) (a : TotalAssignment) :
    CNF.evalTotal a (formula G d z)=true ↔
    CNF.evalTotal (head a) (Seam.formula G d z)=true ∧ (a 0=true → signal G z a) := by
  simp only [formula,old,Pinned.eval_append,Bool.and_eq_true,header,active,Spot.Ordered.head_test,
    first,ite_true,later _ Nat.one_pos,and_true,stays (a:=a) (b:=head a) (fun _ e => (later _ e).symm)]
end
end KnotRoundTrip.Next.Latch
