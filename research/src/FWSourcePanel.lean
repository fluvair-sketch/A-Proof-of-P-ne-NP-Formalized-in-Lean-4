import FWSquareExtra

/-! Put actual archived answers on the grid in generation order.
    A terminal answer is tested on the zero transcript as a separate,
    explicit hypothesis. The theorem does not assert that a general
    refuter must use such an interface for that answer. -/
namespace FinalWeave.SourcePanel
open Complexity KnotRoundTrip.Next Coast.Native
open CoastlineQ.Own CoastlineQ.Own.Cube.OriginCut
open CoastlineQ.Own.Cube (forcedSet Fault forced_answer)
open CoastlineQ.Own.Cube.Bundle (Trail Process Record Alone Output)
open Feedback.Native (demand defend)
open Pairs (Input)
open SquareMask (Idx probe index)
open scoped Classical
noncomputable section
variable {E n j l b h : ℕ} {m : Cube.Machines}

def code (q : Process m) (p : Bits) (i : Idx E) :=
  Trail.answer q.writer.fn q.reader.fn p i.val
def row (q : Process m) (p : Bits) (i : Idx E) :=
  Trail.failure q.writer.fn q.reader.fn p i.val
def lastCode (q : Process m) (p : Bits) (n : ℕ) :=
  Trail.answer q.writer.fn q.reader.fn p (n-1)
def lastRow (q : Process m) (p : Bits) (n : ℕ) :=
  Trail.failure q.writer.fn q.reader.fn p (n-1)

structure Real (q : Process m) (p : Bits) (n : ℕ) (T : Finset Bits) (E : ℕ) : Prop where
  fault : ∀ i : Idx E, Fault p (code q p i) (row q p i)
  distinct : Function.Injective (row (E:=E) q p)
  reported : ∀ i : Idx E, defend m.R.fn p (code q p i)=row q p i
  every : ∀ R, Crossing.contest R → ∀ i : Idx E, defend R p (code q p i)=row q p i
  last : Alone p T (lastCode q p n) (lastRow q p n)
  old : ∀ i : Idx E, row q p i ∈ T ∧ row q p i ∈ forcedSet p
  optional : lastRow q p n ∉ forcedSet p
  passes : ∀ i : Idx E, demand p (lastCode q p n) (row q p i)
  different : ∀ R, Crossing.contest R → ∀ i : Idx E, defend R p (lastCode q p n)≠row q p i

variable {q : Process m} {p : Bits} {T : Finset Bits}

private theorem restrict (f : ℕ → Bits)
    (distinct : Function.Injective (fun i : Fin n => f i.val))
    (before : ∀ i : Idx E, i.val < n) :
    Function.Injective (fun i : Idx E => f i.val) := by
  intro i j eq
  have same : (⟨i.val,before i⟩ : Fin n) = ⟨j.val,before j⟩ := distinct eq
  exact Fin.ext (congrArg (@Fin.val n) same)

set_option maxHeartbeats 650000 in
theorem actual (out : Output m q p n T) (valid : p∈Shore.dom)
    (size : (2^E)^2+1 ≤ (forcedSet p).card) (later : (forcedSet p).card<n) :
    Real q p n T E := by
  have early (i : Idx E) : i.val < (forcedSet p).card :=
    lt_of_lt_of_le i.isLt (Nat.le_of_succ_le size)
  have before (i : Idx E) : i.val < n := (early i).trans later
  have first (i : Idx E) : Fault p (code q p i) (row q p i) :=
    (out.phase i.val (before i)).2 (early i)
  have orig (i : Idx E) : row q p i ∈ T ∧ row q p i ∈ forcedSet p :=
    ⟨(out.final.rows _ (before i)).2.1.1,(out.phase _ (before i)).1.mpr (early i)⟩
  have endAt : n-1<n := by omega
  have last : Alone p T (lastCode q p n) (lastRow q p n) :=
    (out.final.rows _ endAt).2.1
  have free : lastRow q p n ∉ forcedSet p := mt (out.phase _ endAt).1.mp (by omega)
  have pass (i : Idx E) : demand p (lastCode q p n) (row q p i) := by
    by_contra miss
    have eq := (last.2.2 _ (orig i).1).mp miss
    exact free (eq ▸ (orig i).2)
  refine ⟨first,?_,fun i => forced_answer valid m.check (first i),
    fun _ audit i => forced_answer valid audit (first i),last,orig,free,pass,?_⟩
  · unfold row
    exact restrict (Trail.failure q.writer.fn q.reader.fn p) out.final.different before
  intro R audit i eq
  have bad : ¬Coast.Good Shore.body Shore.width p (lastCode q p n) :=
    fun all => (last.2.2 _ last.1).mpr rfl (all _ (out.final.core.typed _ last.1))
  have reject : ¬demand p (lastCode q p n) (defend R p (lastCode q p n)) :=
    ((audit p valid _).mp bad).2
  exact reject (eq.symm ▸ pass i)

variable {A : TM j} {B : Port.Board E}
    (panel : Real q p n T E) (r : Record q A l B)
    (ask : ∀ k : Fin h, Input k.val → ℕ) (hist : Idx E → Input h)
    (law : ∀ x k, hist x k = probe r (index E x)
      (ask k (fun u => hist x (Fin.castLE k.isLt.le u))))
    (full : (2^E)^2=(h+1)*2^b)
    (tag : Idx E → Input b) (read : Input h → Input b → Bits)

include panel law full
theorem separated_any (correct : ∀ i, read (hist i) (tag i)=row q p i)
    (R : Bits → Bits) (audit : Crossing.contest R) (v : Input b) :
    read (fun _ => false) v ≠ defend R p (lastCode q p n) := by
  obtain ⟨i,_,_,eq⟩ := SquareMask.extra r ask hist law full tag read (row q p)
    panel.distinct correct v
  exact fun same => panel.different R audit i (same.symm.trans eq)

theorem separated (correct : ∀ i, read (hist i) (tag i)=defend m.R.fn p (code q p i))
    (v : Input b) :
    read (fun _ => false) v ≠ defend m.R.fn p (lastCode q p n) :=
  separated_any panel r ask hist law full tag read (fun i => (correct i).trans (panel.reported i))
    m.R.fn m.check v

end
end FinalWeave.SourcePanel
#print axioms FinalWeave.SourcePanel.actual
#print axioms FinalWeave.SourcePanel.separated_any
#print axioms FinalWeave.SourcePanel.separated
