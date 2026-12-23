import NRoute
import GTruth
import Mathlib.Algebra.BigOperators.Intervals

/-! A concrete fixed-length family of exact 3-CNFs. Complementary
variable indices equalize sizes. The positive sentinel at the end
forces the candidate reader to include every earlier data bit. -/
namespace KnotRoundTrip.Next.Fan
open Complexity Complexity.SAT
open BarrierRoundTrip.Stars (W)
open scoped Classical
noncomputable section
variable {n : ℕ}

def main (r : Rule n) (j : Fin n) : Clause :=
  [⟨r.value j,j.val⟩,⟨r.value j,j.val⟩,Lit.negVar (r.atBit j).val]
def extra (r : Rule n) (j : Fin n) : Clause :=
  [Lit.pos (n-(r.atBit j).val),Lit.pos 0,Lit.negVar 0]
def signal (n : ℕ) : Clause := [Lit.pos n,Lit.pos n,Lit.pos n]
def batch (r : Rule n) : CNF :=
  (List.ofFn (fun j : Fin n => [main r j,extra r j])).flatten
def repeatEnd (n : ℕ) : CNF := List.replicate (n+1) (signal n)
def formula (r : Rule n) : CNF := batch r ++ repeatEnd n
def source (r : Rule n) := (formula r).encode
def panel (r : Rule n) := Guard.word (source r)

theorem batch_mem {r : Rule n} {c : Clause} :
    c∈batch r ↔ ∃ j, c=main r j ∨ c=extra r j := by
  simp [batch,List.mem_flatten,List.mem_ofFn]

theorem clauses {r : Rule n} {c : Clause} :
    c∈formula r ↔ (∃ j, c=main r j ∨ c=extra r j) ∨ c=signal n := by
  simp [formula,batch_mem,repeatEnd,List.mem_replicate]

theorem syntax_ok (r : Rule n) : (formula r).Is3CNF := by
  intro c m
  rcases clauses.mp m with ⟨j,rfl|rfl⟩|rfl <;> rfl

def read (n : ℕ) (a : TotalAssignment) : Block n := fun i => a i.val

theorem truth (r : Rule n) (a : TotalAssignment) :
    CNF.evalTotal a (formula r)=true ↔ a n=true ∧ r.fits (read n a) := by
  have u (j : Fin n) : Clause.evalTotal a (main r j)=true ↔
      read n a j=r.value j ∨ read n a (r.atBit j)=false := by
    simp [main,read,Clause.evalTotal,Lit.evalTotal,Lit.negVar]
  have e : Clause.evalTotal a (signal n)=true ↔ a n=true := by
    simp [signal,Clause.evalTotal]
  rw [CNF.evalTotal,List.all_eq_true]
  constructor
  · intro h
    exact ⟨e.mp (h _ (clauses.mpr (.inr rfl))),
      fun j => (u j).mp (h _ (clauses.mpr (.inl ⟨j,.inl rfl⟩)))⟩
  rintro ⟨p,k⟩ c h
  rcases clauses.mp h with ⟨j,rfl|rfl⟩|rfl
  · exact (u j).mpr (k j)
  · simp [extra,Clause.evalTotal]
  exact e.mpr p

def Right (a : TotalAssignment) (φ : CNF) :=
  ∀ c d e, [c,d,e]∈φ → Clause.evalTotal a [d,e]=true

theorem good_tail (r : Rule n) (a : TotalAssignment) (h : CNF.evalTotal a (formula r)=true) :
    Right a (formula r) := by
  obtain ⟨last,rows⟩ := (truth r a).mp h
  intro c d e m
  rcases clauses.mp m with ⟨j,u|u⟩|u
  · simp only [main,List.cons.injEq] at u
    obtain ⟨rfl,rfl,rfl,_⟩ := u
    simpa [Clause.evalTotal,Lit.evalTotal,Lit.negVar,read] using (rows j)
  · simp only [extra,List.cons.injEq] at u
    obtain ⟨rfl,rfl,rfl,_⟩ := u
    simp [Clause.evalTotal]
  simp only [signal,List.cons.injEq] at u
  obtain ⟨rfl,rfl,rfl,_⟩ := u
  simp [Clause.evalTotal,last]

theorem length_batch (r : Rule n) : (batch r).length=2*n := by
  have count (m : ℕ) (a b : Fin m → Clause) :
      (List.ofFn (fun j => [a j,b j])).flatten.length=2*m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.ofFn_succ,List.flatten_cons,List.length_append]
      rw [ih (fun j => a j.succ) (fun j => b j.succ)]
      simp;omega
  exact count n (main r) (extra r)

theorem number (r : Rule n) : (formula r).length=3*n+1 := by
  rw [formula,List.length_append,length_batch,repeatEnd,List.length_replicate];omega

def rawSize (n : ℕ) := 10*n^2+46*n+14

theorem block_size (m : ℕ) (f : Fin m → CNF) :
    (CNF.encode (List.ofFn f).flatten).length=∑ j, (f j).encode.length := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ,List.flatten_cons,CNF.encode_append,List.length_append,
      Fin.sum_univ_succ]
    exact congrArg ((f 0).encode.length + ·) (ih _)

theorem batch_size (r : Rule n) :
    (batch r).encode.length=4*n^2+26*n := by
  have each (j : Fin n) : (CNF.encode [main r j,extra r j]).length=28+2*n+4*j.val := by
    have h := (r.atBit j).isLt
    simp only [CNF.length_encode,Clause.length_encode,main,extra,List.foldr_cons,List.foldr_nil,
      Lit.encodeRaw_length,Lit.pos,Lit.negVar]
    omega
  rw [batch,block_size]
  simp_rw [each]
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    smul_eq_mul,← Finset.mul_sum,Fin.sum_univ_eq_sum_range (fun i => i)]
  have s := Finset.sum_range_id_mul_two n
  rw [Nat.mul_sub,Nat.mul_one] at s
  have le : n≤n*n := by nlinarith
  have eq := Nat.sub_add_cancel le
  nlinarith

theorem end_size (m n : ℕ) :
    (CNF.encode (List.replicate m (signal n))).length=m*(14+6*n) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have l : ((signal n).encode++[true,false]).length=14+6*n := by
      simp only [signal,Clause.length_encode,List.foldr_cons,List.foldr_nil,
        Lit.encodeRaw_length,Lit.pos,List.length_append,List.length_cons,List.length_nil]
      omega
    rw [List.replicate_succ,CNF.encode_cons,List.length_append,l,ih]
    ring

theorem size (r : Rule n) : (source r).length=rawSize n := by
  rw [source,formula,CNF.encode_append,List.length_append,batch_size,repeatEnd,end_size,rawSize]
  ring

end
end KnotRoundTrip.Next.Fan
