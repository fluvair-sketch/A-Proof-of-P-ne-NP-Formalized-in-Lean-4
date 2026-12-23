import OracleStage

/-! An entire stream of positive completions, with a controlled
limit. Answers through length n depend on the first n switches.
Infinitely many active stages defeat every fixed deterministic
polynomial clock on arbitrarily large inputs. -/
namespace KnotRoundTrip.Next.OracleControl
open Complexity BarrierRoundTrip
open BarrierRoundTrip.Relative (W fast)
open scoped Classical
noncomputable section
open OracleCompile (Job)

abbrev Stream := ℕ → Bool
def finiteOn (a : Stream) := ∃ k, ∀ n, k≤n → a n=false
def agree (m : ℕ) (a b : Stream) := ∀ i, i < m → a i=b i

variable {U : BooleanOracle} (s : Stage U) (a : Stream)

def stageAt (s : Stage U) (a : Stream) : ℕ → Stage U
  | 0 => s
  | k+1 => stepAt (stageAt s a k) k (a k)
def limit (s : Stage U) (a : Stream) (x : W) := (stageAt s a x.length).A x

theorem stable_stage {a b : Stream} {k : ℕ} (p : agree k a b) :
    stageAt s a k=stageAt s b k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [stageAt,stageAt,ih (fun i v => p i (by omega)),p k (by omega)]

theorem control {a b : Stream} {k : ℕ} (p : agree k a b) : sameTo k (limit s a) (limit s b) := by
  intro x h
  rw [limit,limit,stable_stage s (show agree x.length a b from fun i t => p i (t.trans_le h))]

theorem increases {i j : ℕ} (p : i≤j) : grows (stageAt s a i) (stageAt s a j) := by
  induction p with
  | refl => exact grows.refl _
  | step _ ih => exact ih.trans (next_ok _ _ _).1

theorem long (k : ℕ) : k≤(stageAt s a k).cut := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih => exact Nat.succ_le_of_lt (ih.trans_lt (next_ok _ _ _).2.1)

theorem locked (k : ℕ) : sameTo (stageAt s a k).cut (stageAt s a k).A (limit s a) := by
  intro x l
  rcases le_total k x.length with h|h
  · exact (increases s a h).2 x l
  exact ((increases s a h).2 x (long s a _)).symm

theorem inherits : exposes U (limit s a) := fun z => (stageAt s a _).publicPart z

theorem eventually_quiet {k} (p : ∀ n, k≤n → a n=false) :
    limit s a=(stageAt s a k).A := by
  have f (m) (h : k≤m) : (stageAt s a m).A=(stageAt s a k).A := by
    induction h with
    | refl => rfl
    | @step n h ih => rw [stageAt,p n h];exact ih
  funext x
  let m := max k x.length
  have l : x.length≤(stageAt s a m).cut := (le_max_right _ _).trans (long s a _)
  exact ((locked s a m) x l).symm.trans (congrFun (f m (le_max_left _ _)) x)

theorem errors (p : ¬finiteOn a) (j : Job) (m : ℕ) :
    ∃ n>m, misses j n (limit s a) := by
  unfold finiteOn at p;push Not at p
  obtain ⟨k,h,t⟩ := p (max j.number m)
  have onBit : a k=true := Bool.eq_true_of_not_eq_false t
  have u : swept (stageAt s a (k+1)) k (k+1) := (next_ok _ _ _).2.2 onBit
  obtain ⟨n,l,b,d⟩ := u j (by omega)
  exact ⟨n,by omega,preserved d b (locked s a (k+1))⟩

theorem hard (p : ¬finiteOn a) : probe (limit s a)∉det (limit s a) := by
  intro h
  obtain ⟨j,v⟩ := from_det _ h
  obtain ⟨n,_,t⟩ := errors s a p j 0
  have m := v (sample n)
  simp only [sample,probe,Set.mem_ofPred_eq,List.length_replicate] at m
  exact t m

theorem classification :
    (det (limit s a)=nondet (limit s a) ↔ finiteOn a) ∧
    (probe (limit s a)∈det (limit s a) ↔ finiteOn a) ∧
    probe (limit s a)∈nondet (limit s a) := by
  have yes : finiteOn a → det (limit s a)=nondet (limit s a) := by
    rintro ⟨k,p⟩
    rw [eventually_quiet s a p];exact (stageAt s a k).equal
  have mid : det (limit s a)=nondet (limit s a) → probe (limit s a)∈det (limit s a) :=
    fun x => by rw [x];exact witness _
  have no : probe (limit s a)∈det (limit s a) → finiteOn a := by
    intro h;by_contra p;exact hard s a p h
  exact ⟨⟨no ∘ mid,yes⟩,⟨no,mid ∘ yes⟩,witness _⟩

end
end KnotRoundTrip.Next.OracleControl
