import HiddenPanel

/-!
Deterministic adaptive Boolean queries to the same n+6 bit panels used
for the algebraic test. A decision tree sees only single Boolean entries.
The lower bound holds on both actual panels for one common witness.
-/
namespace BarrierRoundTrip.BooleanPanel
open BarrierRoundTrip.HiddenPanel (panel outcome read_one_cell)
open Weave.OddCube (Corner Filling origin)
open ProjectedDensity (Table Witness project)
open Finset
open scoped Classical

inductive Tree (n : ℕ) where
  | leaf (answer : Bool)
  | ask (r s : Corner) (w : Witness n) (next : Bool → Tree n)

namespace Tree
variable {n : ℕ} {f : Filling}

def run (R : Tree n) (T : Table n) : Bool :=
  match R with
  | .leaf b => b
  | .ask r s w next => run (next (T r s w)) T

def calls (R : Tree n) (T : Table n) : ℕ :=
  match R with
  | .leaf _ => 0
  | .ask r s w next => calls (next (T r s w)) T + 1

def depth : Tree n → ℕ
  | .leaf _ => 0
  | .ask _ _ _ next => max (depth (next false)) (depth (next true)) + 1

theorem calls_le (R : Tree n) (T : Table n) : R.calls T ≤ R.depth := by
  induction R with
  | leaf => exact le_rfl
  | ask r s w next ih =>
    rw [calls,depth]
    apply Nat.succ_le_succ
    cases T r s w
    · exact (ih false).trans (le_max_left _ _)
    · exact (ih true).trans (le_max_right _ _)

def record : Tree n → List (Witness n)
  | .leaf _ => []
  | .ask _ _ w next => w :: record (next false)

def Solves (R : Tree n) (f : Filling) : Prop :=
  ∀ b (a : Witness n), R.run (panel b a) = true ↔
    LocalNatural.total f (project (panel b a)) = 1

/-- An unqueried witness leaves both opposite panels consistent. -/
theorem unseen (R : Tree n) (a : Witness n) (miss : a ∉ R.record) :
    R.run (panel true a) = R.run (panel false a) := by
  induction R with
  | leaf => rfl
  | ask r s w next ih =>
    have ne : w ≠ a := fun e => miss (by rw [record,e]; exact List.mem_cons_self)
    have tail : a ∉ (next false).record := fun h => miss (List.mem_cons_of_mem _ h)
    have quiet (b : Bool) : panel b a r s w = false := by simp [panel,ne]
    rw [run,run,quiet,quiet]
    exact ih false tail

theorem covers (hf : Weave.OddCube.Odd f) (R : Tree n) (ok : R.Solves f)
    (a : Witness n) : a ∈ R.record := by
  by_contra miss
  have pos := (ok true a).mpr ((outcome hf true a).mpr rfl)
  rw [unseen R a miss] at pos
  exact Bool.false_ne_true ((outcome hf false a).mp ((ok false a).mp pos))

private theorem word_count (n : ℕ) :
    (univ : Finset (Witness n)).card = 2^n := by
  simp [Witness]

theorem record_length (hf : Weave.OddCube.Odd f) (R : Tree n) (ok : R.Solves f) :
    2^n ≤ R.record.length := by
  have sub : (univ : Finset (Witness n)) ⊆ R.record.toFinset :=
    fun a _ => List.mem_toFinset.mpr (R.covers hf ok a)
  rw [← word_count n]
  exact (card_le_card sub).trans (List.toFinset_card_le R.record)

/-- Until the first query with the given witness coordinate, every
answer is false and the actual path agrees with the all-zero path. -/
private theorem follows (R : Tree n) (t : ℕ) (b : Bool) (a : Witness n)
    (lt : t < R.record.length) (no : a ∉ R.record.take t) :
    t + 1 ≤ R.calls (panel b a) := by
  induction R generalizing t with
  | leaf => simp [record] at lt
  | ask r s w next ih =>
    rw [calls]
    cases t with
    | zero => exact Nat.succ_le_succ (Nat.zero_le _)
    | succ k =>
      rw [record,List.take_succ_cons] at no
      rw [record,List.length_cons] at lt
      have ne : w ≠ a := fun e => no (e ▸ List.mem_cons_self)
      have quiet : panel b a r s w = false := by simp [panel,ne]
      rw [quiet]
      exact Nat.succ_le_succ (ih false k (Nat.lt_of_succ_lt_succ lt)
        (fun h => no (List.mem_cons_of_mem _ h)))

/-- The lower bound is attained on real promised inputs of each label,
using the very same witness a for both. -/
theorem actual_lower (hf : Weave.OddCube.Odd f) (R : Tree n) (ok : R.Solves f) :
    ∃ a : Witness n, ∀ b, 2^n ≤ R.calls (panel b a) := by
  have pos : 0 < (2:ℕ)^n := Nat.pow_pos (by decide)
  let k := 2^n - 1
  have short : k < 2^n := by unfold k; omega
  have size : (R.record.take k).toFinset.card < (univ : Finset (Witness n)).card := by
    rw [word_count]
    exact lt_of_le_of_lt ((List.toFinset_card_le _).trans (List.length_take_le _ _)) short
  obtain ⟨a,_,absent⟩ := exists_mem_notMem_of_card_lt_card size
  refine ⟨a,fun b => ?_⟩
  have enough := follows R k b a (lt_of_lt_of_le short (R.record_length hf ok))
    (fun h => absent (List.mem_toFinset.mpr h))
  unfold k at enough
  omega

theorem lower (hf : Weave.OddCube.Odd f) (R : Tree n) (ok : R.Solves f) :
    2^n ≤ R.depth := by
  obtain ⟨a,h⟩ := R.actual_lower hf ok
  exact (h true).trans (R.calls_le _)

private def scan : List (Witness n) → Tree n
  | [] => .leaf false
  | w :: ws => .ask origin origin w fun hit => if hit then .leaf true else scan ws

private theorem scan_correct (ws : List (Witness n)) (T : Table n) :
    (scan ws).run T = true ↔ ∃ w ∈ ws, T origin origin w = true := by
  induction ws with
  | nil => simp [scan,run]
  | cons w ws ih =>
    rw [scan,run]
    cases e : T origin origin w <;> simp [run,e,ih]

private theorem scan_depth (ws : List (Witness n)) : (scan ws).depth = ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [scan,depth,ih]

theorem optimal (hf : Weave.OddCube.Odd f) (n : ℕ) :
    ∃ R : Tree n, R.Solves f ∧ R.depth = 2^n := by
  refine ⟨scan (univ : Finset (Witness n)).toList, ?_, ?_⟩
  · intro b a
    rw [scan_correct,outcome hf]
    simpa only [mem_toList,mem_univ,true_and] using read_one_cell b a
  · rw [scan_depth,length_toList,word_count]

end Tree
end BarrierRoundTrip.BooleanPanel

#print axioms BarrierRoundTrip.BooleanPanel.Tree.covers
#print axioms BarrierRoundTrip.BooleanPanel.Tree.actual_lower
#print axioms BarrierRoundTrip.BooleanPanel.Tree.lower
#print axioms BarrierRoundTrip.BooleanPanel.Tree.optimal
