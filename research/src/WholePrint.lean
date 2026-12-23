import WholeLocal
import WholeCodec

/-! The entire return. The first N coordinates implement the
rectangular hull. Each link is a three-literal clause requiring
the one named public assignment only at S=X=1. All other phases
allow the whole hull. No original board or request arguments. -/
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

def link (z : W) (i : ℕ) : Clause :=
  [Lit.negVar (2+N z),Lit.negVar (3+N z),⟨best z i,i⟩]
def links (z : W) : CNF := (List.range (N z)).map (link z)
def form (d : Bool) (z : W) : CNF :=
  base z++((piece d z).mapVar (·+N z)++links z)
def emit (d : Bool) (z : W) := (form d z).encode

theorem shape (d : Bool) (z : W) : (form d z).Is3CNF := by
  intro c h
  rcases List.mem_append.mp h with v|v
  · exact Overall.typed _ _ v
  rcases List.mem_append.mp v with h|h
  · exact (three _ _).mapVar (·+N z) _ h
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
  rfl
theorem piece_fp (d : Bool) : (fun z => (piece d z).encode)∈FP := by
  have v := Cobham.appendFn_mem_FP (constFn_mem_FP (Square.header d).encode)
    (Cobham.appendFn_mem_FP (constFn_mem_FP pins.encode) core_fp)
  exact mem_FP_of_eq v (fun _ => by simp only [piece,CNF.encode_append])
theorem link_fp : (fun z => (links z).encode)∈FP := by
  have a := Flags.item.minus ((UnaryFn.const 2).add (size_fp.comp pairFst_mem_FP))
  have b := Flags.item.minus ((UnaryFn.const 3).add (size_fp.comp pairFst_mem_FP))
  have p := FPPred.getBit (mem_FP_comp pairFst_mem_FP (Elevator.Middle.col_fp true)) UnaryFn.index
  have u : Flags.item (fun z => ⟨best (pairFst z) (pairSnd z).length,(pairSnd z).length⟩) :=
    ⟨UnaryFn.index,p.not.of_iff fun _ => by simp [best,Assignment.get]⟩
  exact Flags.indexed size_fp link (Flags.triple a b u)
theorem fast (d : Bool) : emit d∈FP := by
  have v := Cobham.appendFn_mem_FP base_fp
    (Cobham.appendFn_mem_FP (CodeWindows.shift_fp size_fp (piece_fp d)) link_fp)
  refine mem_FP_of_eq v fun z => ?_
  simp only [emit,form,CNF.encode_append,CodeWindows.shift_formula]

def inside (z : W) (a : TotalAssignment) := skip (N z) a
def watches (z : W) (a : TotalAssignment) :=
  a (2+N z)=true → a (3+N z)=true → ∀ i<N z, a i=best z i
def solution (d : Bool) (z : W) (a : TotalAssignment) :=
  legal z a ∧ valid d z (inside z a) ∧ watches z a

theorem linked (z : W) (a : TotalAssignment) :
    CNF.evalTotal a (links z)=true ↔ watches z a := by
  have b (i) : Clause.evalTotal a (link z i)=true ↔
      (a (2+N z)=true → a (3+N z)=true → a i=best z i) := by
    simp only [link,Clause.evalTotal,List.any_cons,List.any_nil,Lit.negVar,Lit.evalTotal]
    cases a (2+N z) <;> cases a (3+N z) <;> simp
  simp only [links,CNF.evalTotal,List.all_map,List.all_eq_true,Function.comp_apply,List.mem_range,b,watches]
  exact ⟨fun h p q i l => h i l p q,fun h i l p q => h p q i l⟩

theorem iff_solution (d : Bool) (z : W) (a : TotalAssignment) :
    CNF.evalTotal a (form d z)=true ↔ solution d z a := by
  rw [form,Pinned.eval_append,Pinned.eval_append,Bool.and_eq_true,Bool.and_eq_true,
    TapeCuts.eval_shift,rows,logic,linked];rfl

def join (z : W) (a b : TotalAssignment) : TotalAssignment :=
  fun i => if i<N z then a i else b (i-N z)
theorem joins (z : W) (a b : TotalAssignment) (i : ℕ) :
    join z a b (i+N z)=b i := by
  simp only [join,ite_eq_right (not_lt_of_ge (Nat.le_add_left _ _)),Nat.add_sub_cancel]
theorem read_all (z : W) (a b : TotalAssignment) : inside z (join z a b)=b :=
  funext fun i => joins _ _ _ i
theorem combine {b : TotalAssignment} (l : legal z a) (v : valid d z b)
    (e : b 2=true → b 3=true → ∀ i<N z, a i=best z i) :
    CNF.evalTotal (join z a b) (form d z)=true := by
  rw [iff_solution,solution,read_all]
  refine ⟨transfer l (fun _ k => ite_eq_left k),v,?_⟩
  rw [watches,joins,joins]
  exact fun p q i h => (ite_eq_left h).trans (e p q i h)
theorem low (h : legal z a) (d : Bool) :
    CNF.evalTotal (join z a dark) (form d z)=true :=
  combine h (basic d z).1 (fun e => (Bool.false_ne_true e).elim)
theorem full_ok (h : clean z) (d : Bool) :
    CNF.evalTotal (join z (best z) full) (form d z)=true :=
  combine (highest h) (basic d z).2.2.2 (fun _ _ _ _ => rfl)

theorem truth (z : W) (d : Bool) : emit d z∈ThreeSAT.language ↔ clean z := by
  rw [emit,ThreeSAT.encode_mem_language_iff,and_iff_right (shape _ _),
    CNF.satisfiable_iff_functionSatisfiable_internal]
  exact ⟨fun ⟨_,v⟩ => possible (((iff_solution _ _ _).mp v).1),
    fun t => ⟨_,full_ok t _⟩⟩
end Expand
end
end KnotRoundTrip.Next.Overall
