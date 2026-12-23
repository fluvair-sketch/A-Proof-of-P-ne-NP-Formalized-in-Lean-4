import LateMax

/-! The program has the whole middle board and all previously obtained
answers. A decision tree may depend on them and on the queried address.
Every visit reveals an entire block. Switching or revisiting is free.
The family of possible *future* completions must really allow a block
to vary, which is distinct from a fixed public generator. -/
namespace KnotRoundTrip.Next.Late
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Fan (Block)
open scoped Classical
noncomputable section
variable {n k : ℕ} {A : Type}

inductive Tree (n k : ℕ) (A : Type) where
  | out (a : A)
  | openAt (j : Fin k) (next : Choice n → Tree n k A)

def run (p : Sheet n k) : Tree n k A → List (Fin k × Choice n) × A
  | .out a => ([],a)
  | .openAt j f =>
    let tail := run p (f (p j))
    ((j,p j)::tail.1,tail.2)

def visits (p : Sheet n k) (T : Tree n k A) := ((run p T).1.map Prod.fst).toFinset
def output (p : Sheet n k) (T : Tree n k A) := (run p T).2

theorem replay {p q : Sheet n k} (T : Tree n k A)
    (h : ∀ j∈visits p T,p j=q j) : run p T=run q T := by
  induction T with
  | out a => rfl
  | openAt j f ih =>
    have t : p j=q j := h j (by simp [visits,run])
    have old : ∀ i∈visits p (f (p j)),p i=q i := by
      intro i u
      apply h i
      simp only [visits,run,List.map_cons,List.toFinset_cons,Finset.mem_insert]
      exact .inr u
    have e := ih (p j) old
    rw [run,run,←t,e]

theorem avoid {j : Fin k} {T : Tree n k A}
    (h : j∉visits (blank n k) T) (v : Block n) :
    run (blank n k) T=run (atOne j v) T := by
  apply replay
  intro i m
  have e : i≠j := fun eq => h (eq ▸ m)
  simp [atOne,e,blank]

theorem unfinished {p : Sheet n k} (T : Tree n k A) (h : (run p T).1.length<k) :
    ∃ j, j∉visits p T := by
  by_contra! all
  have c : visits p T=Finset.univ := Finset.eq_univ_of_forall all
  have l : (visits p T).card≤(run p T).1.length :=
    calc
      _ ≤ ((run p T).1.map Prod.fst).length := by apply List.toFinset_card_le
      _ = _ := by rw [List.length_map]
  rw [c,Finset.card_univ,Fintype.card_fin] at l
  omega

theorem last_free (n k : ℕ) :
    board (blank n (k+1))=board (blank n k)++(segment (none : Choice n)).encode := by
  have append : body (blank n (k+1))=body (blank n k)++segment (none : Choice n) := by
    unfold body blank
    rw [List.ofFn_succ_last,List.flatten_append,List.flatten_cons,List.flatten_nil,List.append_nil]
  simp only [board,form,append,CNF.encode_append,List.append_assoc]

theorem last_locked (v : Block n) (k : ℕ) :
    board (atOne (Fin.last k) v)=board (blank n k)++(segment (some v)).encode := by
  have append : body (atOne (Fin.last k) v)=body (blank n k)++segment (some v) := by
    have e : (fun i : Fin k => segment (atOne (Fin.last k) v i.castSucc))=
        fun j => segment (blank n k j) := by
      funext i
      simp [atOne,blank,Fin.castSucc_ne_last]
    unfold body
    rw [List.ofFn_succ_last,List.flatten_append,e,List.flatten_cons,List.flatten_nil,List.append_nil]
    simp [atOne]
  simp only [board,form,append,CNF.encode_append,List.append_assoc]

theorem visible (v : Block n) (k : ℕ) :
    (board (blank n (k+1))).take (bytes n k)=
      (board (atOne (Fin.last k) v)).take (bytes n k) := by
  rw [last_free,last_locked,←length (blank n k),List.take_left,List.take_left]
end
end KnotRoundTrip.Next.Late
