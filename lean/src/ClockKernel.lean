import ClockFibre

/-! Use the actual eight rows and the old twelve-bit total. The mate
indices here only locate the two bundles in the original board, before
the ordinary straight connections. No address or port is twisted on
the return. The answer matrix additionally records a certified NO. -/
namespace BarrierRoundTrip.Timing
open Complexity SecondExchange
open Weave.OddCube (Corner Filling Odd)
open Thread (Built ports allowed)
open Stars (W vertex live)
open scoped Classical
noncomputable section

def block (d s : Bool) (i : Corner) : Filling :=
  fun j => (decide (j=i) && d) || (decide (j=Cut.mate i) && s)
def read (G : Corner → Filling) := decide (total K15Code.f G=1)

private theorem col_odd (d s : Bool) (j : Corner) :
    Odd (fun i => block d s i j) ↔ (d ^^ s)=true := by
  unfold Weave.OddCube.Odd
  rcases j with ⟨a,b,c⟩
  cases d <;> cases s <;> cases a <;> cases b <;> cases c <;> decide

theorem fold (d s : Bool) : read (block d s) = (d ^^ s) := by
  apply Bool.eq_iff_iff.mpr
  rw [read,decide_eq_true_iff,← ThreeBarriers.same_fold,LocalNatural.accept_iff odd_k15]
  exact ⟨fun h => (col_odd _ _ _).mp (h Weave.OddCube.origin),
    fun on j => (col_odd _ _ j).mpr on⟩

/-- At full positive coverage, this is the original board itself. -/
theorem original {y a : W} (b : Shores.linked y) (v : vertex y a) :
    block true (decide (live y a)) = truthRow (Static.base y) (Static.main a) := by
  funext i j
  apply Bool.eq_iff_iff.mpr
  simp only [block,truthRow,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,and_true]
  exact ((b a v).2.2.1.1 i j).symm

theorem cell_latched {d s : Signal} (hd : latched d) (hs : latched s) (i j : Corner) :
    latched (fun t => block (d t) (s t) i j) := by
  intro u v le
  simp only [block,Bool.or_eq_true,Bool.and_eq_true]
  exact fun h => h.imp (fun q => ⟨q.1,hd _ _ le q.2⟩) (fun q => ⟨q.1,hs _ _ le q.2⟩)

namespace Run
variable {x y h : W} (R : Run y)

def table (a : W) (includeNo : Bool) (t : ℕ) :=
  block (R.direct a t) (if includeNo then R.full a t else R.pos a t)
def kernel (a : W) (includeNo : Bool) : Signal := fun t => read (R.table a includeNo t)
def cellTimers (a : W) (b : Bool) (T : ℕ) : Corner → Filling :=
  fun i j => watch (fun t => R.table a b t i j) T

theorem full_mono (a : W) : latched (R.full a) := by
  intro u v le
  simp only [full,Bool.or_eq_true]
  exact fun h => h.imp (R.pos_mono a _ _ le) (R.neg_mono a _ _ le)

theorem all_cells (a : W) (b : Bool) (T : ℕ) : R.cellTimers a b T=R.table a b T := by
  funext i j
  cases b
  · exact same (cell_latched (R.direct_mono a) (R.pos_mono a) i j) T
  · exact same (cell_latched (R.direct_mono a) (R.full_mono a) i j) T

theorem outputs (a : W) :
    R.kernel a false=R.raw a ∧ R.kernel a true=R.answered a := by
  constructor <;> funext t <;> exact fold _ _

theorem raw_table {a : W} (b : Shores.linked y) (v : vertex y a) (T : ℕ)
    (d : R.direct a T=true) (p : R.pos a T=true ↔ live y a) :
    R.table a false T=truthRow (Static.base y) (Static.main a) := by
  have eq : R.pos a T = decide (live y a) :=
    Bool.eq_iff_iff.mpr (p.trans decide_eq_true_iff.symm)
  rw [table,d,ite_eq_right (by decide),eq]
  exact original b v

def between (a : W) (T : ℕ) := watch (R.kernel a false) T ^^ watch (R.kernel a true) T
def before (a : W) (T : ℕ) := read (R.cellTimers a false T) ^^ read (R.cellTimers a true T)
def finalGate (a : W) := mix (R.kernel a false) (R.kernel a true)

/-- There are three legitimate places to attach the instrument. All 128
input clocks and the single output clock agree with their alarms. Only
two first-arrival latches located between the folds and XOR can disagree. -/
theorem positions (a : W) (T : ℕ) :
    R.before a T=R.neg a T ∧ alarm (R.finalGate a) T=R.neg a T ∧
    watch (R.finalGate a) T=R.neg a T ∧ R.between a T=R.split a T := by
  have e : R.finalGate a=R.weave a := by rw [finalGate,(R.outputs _).1,(R.outputs _).2];rfl
  have eq := congrFun ((e).trans (R.alarm_eq a)) T
  refine ⟨?_,eq,?_,?_⟩
  · rw [before,all_cells,all_cells];exact eq
  · rw [e,R.after];exact congrFun (R.alarm_eq a) T
  · rw [between,(R.outputs _).1,(R.outputs _).2];rfl

theorem local_word (b : Built x y) (u : Shores.hole y h) (T : ℕ)
    (d : R.direct h T=true) (n : R.neg h T=true)
    (apart : start (R.direct h) ≠ start (R.neg h)) (a : W) (r : Filling) :
    (if R.defect a T then r else Cut.blank) = Plain.residue y a r := by
  simp [Plain.spike b u,R.unique_support b u,d,n,apart]

theorem value (b : Built x y) (u : Shores.hole y h) (T : ℕ)
    (d : R.direct h T=true) (n : R.neg h T=true)
    (apart : start (R.direct h) ≠ start (R.neg h)) (a : W) (p : a ∈ ports x) :
    (R.before a T=true ↔ Static.value (Static.base y) a=1) ∧
    (watch (R.finalGate a) T=true ↔ a=h) ∧ R.between a T=false := by
  obtain ⟨e,f,_⟩ := R.settled b u T d n apart a
  obtain ⟨first,_,last,mid⟩ := R.positions a T
  have eq : R.neg a T=Thread.marked y a := (congrFun (R.alarm_eq a) T).symm.trans e
  have v := (b.2.1 _).mpr (allowed.mp p)
  rw [first,last,eq,Thread.marked,decide_eq_true_iff,mid,f]
  exact ⟨(and_iff_right v).trans ((b.1 a v).2.2.2).symm,Thread.singleton b u _,rfl⟩

theorem one_discrepancy (b : Built x y) (u : Shores.hole y h) (T : ℕ)
    (d : R.direct h T=true) (n : R.neg h T=true)
    (apart : start (R.direct h) ≠ start (R.neg h)) :
    (∑ a ∈ ports x, Thread.bit (R.defect a T))=1 := by
  rw [← Plain.unit b]
  apply Finset.sum_congr rfl
  intro a p
  simp [Thread.bit,Plain.numeric b u p,R.unique_support b u,d,n,apart]
end Run
end
end BarrierRoundTrip.Timing
#print axioms BarrierRoundTrip.Timing.fold
#print axioms BarrierRoundTrip.Timing.Run.all_cells
#print axioms BarrierRoundTrip.Timing.Run.raw_table
#print axioms BarrierRoundTrip.Timing.Run.positions
#print axioms BarrierRoundTrip.Timing.Run.local_word
#print axioms BarrierRoundTrip.Timing.Run.value
#print axioms BarrierRoundTrip.Timing.Run.one_discrepancy
