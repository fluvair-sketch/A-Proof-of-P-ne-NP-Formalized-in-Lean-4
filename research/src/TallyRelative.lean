import TallyDecode
import TallyRuntime
import SparseRamsey

/-! The tally obstruction from Creiner and Jackson, Theorem 3.6,
for the pinned machine convention. The table length is an actual
FP bound computed before reading an answer. -/
namespace KnotRoundTrip.Next.Tally
open Complexity
open scoped Classical
noncomputable section
open OracleControl (Spec accepts test size ceiling time local_test det nondet)
open Sparse (oracle)
open BarrierRoundTrip.Relative (fast)

def prep (D : Spec) (x : W) := pair x (ones (size D x))
def first (z : W) := pairFst (column 0 z)
def data (D : Spec) (u : W) :=
  D.pre.val (pair (first (pairFst u)) (pairSnd u))

theorem prep_fp (D : Spec) : prep D∈FP :=
  mem_FP_pair id_mem_FP (OracleControl.size_fp D).mem_FP
theorem first_fp : first∈FP := mem_FP_comp (column_fp 0) pairFst_mem_FP
theorem width (z : W) : (first z).length≤z.length := by
  have t := pairFst_length_le (column 0 z)
  simp only [column,Sparse.word,List.length_map,List.length_range] at t
  exact t.trans (Nat.div_le_self _ _)
theorem data_fp (D : Spec) : data D∈FP := by
  have t := mem_FP_comp pairFst_mem_FP first_fp
  have q := mem_FP_pair t pairSnd_mem_FP
  exact mem_FP_comp q D.pre.property

def verify (D : Spec) : Language :=
  {u | D.lo.eval (first (pairFst u)).length≤(pairSnd u).length ∧
    (pairSnd u).length≤D.hi.eval (first (pairFst u)).length ∧
    test D.verifier (table (pairFst u)) (data D u)=true}

theorem verify_fast (D : Spec) : verify D∈P := by
  have q (p : Polynomial ℕ) :
      UnaryFn (fun z => p.eval (first (pairFst z)).length) :=
    (UnaryFn.length (polyRulerFn_mem_FP p (mem_FP_comp pairFst_mem_FP first_fp))).of_eq
      (fun _ => polyRuler_length _ _)
  have y := UnaryFn.length pairSnd_mem_FP
  exact FPPred.mem_P ((FPPred.le (q D.lo) y).and ((FPPred.le y (q D.hi)).and
    (Sparse.observed allowed D.verifier pairFst_mem_FP (data_fp D))))

def task (D : Spec) : Language := {z | accepts (table z) D (first z)}

theorem task_np (D : Spec) : task D∈NP := by
  apply mem_NP_of_poly_witness D.hi (verify_fast D)
  · intro x y h
    have q := h.2.1
    simp only [pairFst_pair,pairSnd_pair] at q
    exact q.trans (OracleControl.mono D.hi (width x))
  intro z
  simp only [verify,task,accepts,Set.mem_ofPred_eq,pairFst_pair,pairSnd_pair,data]

theorem faithful {S : Language} (p : S⊆unary) (D : Spec) (x : W) :
    alternate (oracle S) 0 (prep D x)∈task D ↔ accepts (oracle S) D x := by
  have a : first (alternate (oracle S) 0 (prep D x))=x := by
    rw [first,recover,prep,pairFst_pair]
  have le : size D x ≤ (prep D x).length := by
    rw [prep,pair_length,ones,List.length_replicate];omega
  simp only [task,Set.mem_ofPred_eq,a,accepts]
  apply exists_congr
  intro v
  apply and_congr_right;intro _
  apply and_congr_right;intro h
  rw [local_test (A:=table _) (B:=oracle S) (j:=D.verifier)
    (z:=D.pre.val (pair x v))
    (fun u k => true_table p (prep D x) u (k.trans_le ((ceiling h).trans le)))]

theorem on_tally (e : P=NP) {S : Language} (p : S⊆unary) : det (oracle S)=nondet (oracle S) := by
  refine Set.Subset.antisymm (OracleControl.subset _) ?_
  intro L h
  obtain ⟨D,q⟩ := OracleControl.compiles h
  have a : task D∈P := e.symm ▸ task_np D
  have r := easy (prep_fp D) a (oracle S)
  have f : output (oracle S) (prep D) (task D)=L :=
    Set.ext (fun x => (faithful p D x).trans (q x))
  rw [f] at r;exact r

end
end KnotRoundTrip.Next.Tally
