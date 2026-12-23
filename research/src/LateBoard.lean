import P2Bridge
import P2Model

/-! The board at the reverse transfer is still being printed.
Every block is either free or fixes the n data variables to one
specified vector. Every clause has exactly three literals, and each
block has exactly the same bit length in every completion. -/
namespace KnotRoundTrip.Next.Late
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Fan (Block signal)
open scoped Classical
noncomputable section

abbrev Choice (n : ℕ) := Option (Block n)
abbrev Sheet (n k : ℕ) := Fin k → Choice n
variable {n k : ℕ}
def wide (n : ℕ) := 3*n^2+11*n
def header (n : ℕ) : CNF := [signal n]
def bytes (n k : ℕ) := 14+6*n+k*wide n

def slot (c : Choice n) (i : Fin n) : Clause :=
  match c with
  | none => [Lit.pos i.val,Lit.negVar i.val,Lit.pos i.val]
  | some w => [⟨w i,i.val⟩,⟨w i,i.val⟩,⟨w i,i.val⟩]
def segment (c : Choice n) : CNF := List.ofFn (slot c)
def body (p : Sheet n k) : CNF := (List.ofFn (fun j => segment (p j))).flatten
def form (p : Sheet n k) : CNF := header n ++ body p
def board (p : Sheet n k) : W := (form p).encode
def blank (n k : ℕ) : Sheet n k := fun _ => none
def atOne (j : Fin k) (v : Block n) : Sheet n k :=
  fun r => if r=j then some v else none
def top (n : ℕ) : Block n := fun _ => true
def bits (c : Choice n) := c.getD (top n)

theorem unit (p : Sheet n k) (c : Clause) : c∈form p ↔
    c=signal n ∨ ∃ j i, c=slot (p j) i := by
  simp [form,header,body,List.mem_flatten,List.mem_ofFn,segment]
  exact or_congr Iff.rfl (exists_congr fun _ => exists_congr fun _ => eq_comm)

theorem typed (p : Sheet n k) : (form p).Is3CNF := by
  intro c mem
  rcases (unit p c).mp mem with rfl|⟨j,i,rfl⟩
  · rfl
  unfold slot;split <;> rfl

theorem valid (p : Sheet n k) (w : W) :
    CNF.eval w (form p)=true ↔ Assignment.get w n=true ∧
    ∀ j v, p j=some v → ∀ i : Fin n, Assignment.get w i.val=v i := by
  have h : Clause.eval w (signal n)=true ↔ Assignment.get w n=true := by
    simp [signal,Clause.eval,Lit.eval,Lit.pos]
  have fixed (v : Block n) (i : Fin n) :
      Clause.eval w (slot (some v) i)=true ↔ Assignment.get w i.val=v i := by
    simp [slot,Clause.eval,Lit.eval]
  rw [CNF.eval,List.all_eq_true]
  constructor
  · intro a
    refine ⟨h.mp (a _ ((unit p _).mpr (.inl rfl))),fun j v e i => (fixed v i).mp ?_⟩
    exact a _ ((unit p _).mpr (.inr ⟨j,i,by rw [e]⟩))
  rintro ⟨s,f⟩ c m
  rcases (unit p _).mp m with rfl|⟨j,i,rfl⟩
  · exact h.mpr s
  cases e : p j with
  | none =>
    cases v : Assignment.get w i.val <;>
      simp [slot,Clause.eval,Lit.eval,Lit.pos,Lit.negVar,v]
  | some v => exact (fixed v i).mpr (f j v e i)

theorem token_size (c : Choice n) (i : Fin n) :
    (CNF.encode [slot c i]).length=14+6*i.val := by
  cases c <;> simp only [slot,CNF.length_encode,Clause.length_encode,List.foldr_cons,
    List.foldr_nil,Lit.encodeRaw_length,Lit.pos,Lit.negVar] <;> omega

theorem segment_size (c : Choice n) : (segment c).encode.length=wide n := by
  have e : segment c=(List.ofFn (fun i => [slot c i])).flatten := by
    have gen (m : ℕ) (f : Fin m → Clause) : List.ofFn f=(List.ofFn (fun i => [f i])).flatten := by
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [List.ofFn_succ,List.ofFn_succ,List.flatten_cons,←ih (fun j => f j.succ)]
        rfl
    exact gen _ _
  rw [e,Fan.block_size]
  simp_rw [token_size]
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    smul_eq_mul,←Finset.mul_sum,Fin.sum_univ_eq_sum_range (fun i => i)]
  have s := Finset.sum_range_id_mul_two n
  rw [Nat.mul_sub,Nat.mul_one] at s
  have le : n≤n*n := by nlinarith
  have a := Nat.sub_add_cancel le
  unfold wide;nlinarith

theorem header_size (n : ℕ) : (header n).encode.length = 14+6*n := by
  simpa [header] using Fan.end_size 1 n

theorem length (p : Sheet n k) : (board p).length=bytes n k := by
  rw [board,form,CNF.encode_append,List.length_append,header_size,body,Fan.block_size]
  simp only [segment_size,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,bytes]

theorem room (n k : ℕ) : n<bytes n k := by unfold bytes;omega

end
end KnotRoundTrip.Next.Late
