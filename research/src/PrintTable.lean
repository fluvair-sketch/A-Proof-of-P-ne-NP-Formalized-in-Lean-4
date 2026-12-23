import PrintLevel
import OracleTicket
import TallyRelative

/-! If a printable superset is available, query an entire finite
table of candidate words for all lengths up to a polynomial bound.
All queries are derived from the current input, before the answers. -/
namespace KnotRoundTrip.Next.Printability
open Complexity
open BarrierRoundTrip.OracleCompile (Job Code)
open OracleControl (test time)
open Sparse (W rule oracle)
open scoped Classical
noncomputable section
open Complexity.SAT (Assignment)
open Tally (column column_fp first first_fp)
open OracleControl (Spec size size_fp)
open BatchRead (values column0)
variable {R S : Language} {q : W → ℕ} {f : W → W}

def amount {q : W → ℕ} (u : UnaryFn q) :=
  (Cobham.output_length_poly_of_mem_FP u.mem_FP).choose
def stride (D : Spec) (p : Polynomial ℕ) (x : W) := p.eval (size D x)+1
def volume (D : Spec) (p : Polynomial ℕ) (x : W) := (size D x+1)*stride D p x
def query (D : Spec) (p : Polynomial ℕ) (f : W → W) (z : W) :=
  let s := stride D p (pairFst z)
  let i := (pairSnd z).length
  f (pair (rule (i/s)) (rule (i%s)))

theorem stride_fp (D : Spec) (p : Polynomial ℕ) : UnaryFn (stride D p) := by
  have t : UnaryFn (fun z => p.eval (size D z)) :=
    (UnaryFn.length (polyRulerFn_mem_FP p (size_fp D).mem_FP)).of_eq
      (fun z => by rw [polyRuler_length,List.length_replicate])
  exact t.add (UnaryFn.const 1)
theorem volume_fp (D : Spec) (p : Polynomial ℕ) : UnaryFn (volume D p) :=
  ((size_fp D).add (UnaryFn.const 1)).mul (stride_fp D p)
theorem query_fp (D : Spec) (p : Polynomial ℕ) (h : f∈FP) : query D p f∈FP := by
  have v := (stride_fp D p).lift
  have a := mem_FP_pair (UnaryFn.index.div v).mem_FP (UnaryFn.index.mod v).mem_FP
  exact mem_FP_comp a h

theorem listed_at (D : Spec) (u : UnaryFn q) (h : covers R q f)
    (x w : W) (r : w∈R) (e : w.length≤size D x) :
    ∃ i < (padded (volume D (amount u)) x).length,
      query D (amount u) f (pair x (rule i))=w := by
  obtain ⟨j,b,k⟩ := h w r
  let s := stride D (amount u) x
  have l : q (rule w.length) ≤ (amount u).eval w.length := by
    have t := (Cobham.output_length_poly_of_mem_FP u.mem_FP).choose_spec (rule w.length)
    simpa only [amount,rule,List.length_replicate] using t
  have m : j<s := (b.trans_le (l.trans (OracleControl.mono _ e))).trans_le (Nat.le_succ _)
  have a : 0<s := Nat.zero_lt_succ _
  let i := j+s*w.length
  have div : i/s=w.length := by rw [show i=j+s*w.length from rfl,Nat.add_mul_div_left _ _ a,
    Nat.div_eq_of_lt m,zero_add]
  have rem : i%s=j := by rw [show i=j+s*w.length from rfl,Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt m]
  have c : i<volume D (amount u) x := by
    calc
      _ < s+s*w.length := Nat.add_lt_add_right m _
      _ = (w.length+1)*s := by rw [Nat.succ_mul,Nat.mul_comm w.length s,Nat.add_comm]
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.succ_le_succ e)
  refine ⟨i,?_,?_⟩
  · rw [padded,pair_length,rule,List.length_replicate];omega
  simp only [query,pairFst_pair,pairSnd_pair,rule,List.length_replicate]
  change f (pair (rule (i/s)) (rule (i%s)))=w
  rwa [div,rem]

def lookup (g : W → W) (z v : W) :=
  ∃ i < (column 0 z).length,
    g (pair (first z) (rule i))=v ∧ Assignment.get (column 1 z) i=true
def table (g : W → W) (z : W) : BooleanOracle := fun v => decide (lookup g z v)

theorem permitted {g : W → W} (p : g∈FP) : Sparse.permitted (table g) := by
  have z := mem_FP_comp pairFst_mem_FP pairFst_mem_FP
  have v := mem_FP_comp pairFst_mem_FP pairSnd_mem_FP
  have t := mem_FP_comp z first_fp
  have q := mem_FP_comp (mem_FP_pair t UnaryFn.index.mem_FP) p
  have r := (BarrierRoundTrip.Board.eq_fp q v).and
    (FPPred.getBit (mem_FP_comp z (column_fp 1)) UnaryFn.index)
  have n := UnaryFn.length (mem_FP_comp pairFst_mem_FP (column_fp 0))
  refine (FPPred.exists_lt n r).of_iff ?_
  intro x
  rw [table,decide_eq_true_eq]
  simp only [lookup,Function.comp_apply,pairFst_pair,pairSnd_pair,rule,
    List.length_replicate,Assignment.get]

theorem complete {g : W → W} {a : W → ℕ} (x w : W) (S : Language)
    (p : w∈S → ∃ i<(padded a x).length, g (pair x (rule i))=w) :
    table g (values (oracle S) (padded a) g x) w = oracle S w := by
  let z := values (oracle S) (padded a) g x
  have t : column 0 z=padded a x := column0 _ _ _ _
  have u : first z=x := by rw [first,t,padded,pairFst_pair]
  have r (i) (h : i<(padded a x).length) :
      Assignment.get (column 1 z) i = oracle S (g (pair x (rule i))) :=
    (BatchRead.both _ _ _ x h).2
  suffices m : lookup g z w ↔ w∈S from decide_eq_decide.mpr m
  rw [lookup,t,u]
  constructor
  · rintro ⟨i,h,e,v⟩
    rw [r i h,e] at v;exact of_decide_eq_true v
  intro e
  obtain ⟨i,h,k⟩ := p e
  exact ⟨_,h,k,(r _ h).trans (by rw [k];exact decide_eq_true e)⟩

end
end KnotRoundTrip.Next.Printability
