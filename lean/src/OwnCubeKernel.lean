import OwnCubeCommon
import OwnCubeExtension
import FWKernelTwist

/-! The original K15 table with one code replaced by the actual
center. First keep the eight old challenge rows, then let the same
global counterexample finder update the changed column. -/
namespace CoastlineQ.Own.Cube.Fold
open Complexity Complexity.CircuitCode
open KnotRoundTrip.Next Feedback.Native
open PNP.Replay
open Port FinalWeave.Cube FinalWeave.Kernel
open Weave.OddCube Weave.Cauchy
open scoped Classical
noncomputable section

variable {E r h w : ℕ} (b : Board E) (e : Corner ↪ Slot E) (k : Corner)
  {A R : W → W} {y : W}

def stored : Panel := fun i j =>
  decide (demand b.page (b.codes (e i)).encode (b.row (e j)))

def replace (i : Corner) := if i=k then b.base else (b.codes (e i)).encode

def frozen : Panel := fun i j =>
  decide (demand b.page (replace b e k i) (b.row (e j)))

def output (d : W → W) : Panel := fun i j =>
  decide (demand b.page (replace b e k i) (d (replace b e k j)))

theorem initial : SecondExchange.total K15Code.f (stored b e)=1 := (board_kernel b e id).1

theorem old (i j : Corner) : stored b e i j=true ↔ i≠j := by
  simp only [stored,decide_eq_true_iff,cell,ne_eq,b.distinct.eq_iff,e.injective.eq_iff]
  exact ⟨Ne.symm,Ne.symm⟩

theorem replaced (center : Center b) (i j : Corner) :
    frozen b e k i j=true ↔ (i=k ∨ i≠j) := by
  by_cases hit : i=k
  · rw [frozen,replace,ite_eq_left hit,decide_eq_true_iff]
    exact iff_of_true (center.pass _) (.inl hit)
  rw [or_iff_right hit,←old b e]
  unfold frozen stored replace
  rw [ite_eq_right hit]

theorem toggle_one (center : Center b) :
    frozen b e k = overlay (stored b e) (pulse (k,k)) := by
  funext i j
  apply Bool.eq_iff_iff.mpr
  rw [replaced b e k center,overlay,pulse]
  dsimp only
  by_cases l : j=k
  · subst j
    rw [ite_eq_left rfl]
    by_cases a : i=k
    · subst i
      have z := Bool.eq_false_iff.mpr (mt (old b e k k).mp (not_not.mpr rfl))
      rw [z]
      exact iff_of_true (.inl rfl) (by simp [bitXor])
    rw [beq_eq_false_iff_ne.mpr a,(old b e i k).mpr a]
    exact iff_of_true (.inr a) rfl
  rw [ite_eq_right l]
  have none (v : Bool) : bitXor v false=v := by cases v <;> rfl
  rw [none,old]
  exact ⟨fun h => h.elim (fun g v => l (v.symm.trans g)) id,Or.inr⟩

theorem loses (center : Center b) : SecondExchange.total K15Code.f (frozen b e k)≠1 := by
  intro pass
  have h := neutral pass
  rw [toggle_one b e k center,linear,neutral (initial b e),toggle] at h
  contradiction

theorem measured (side : Middle b y) (audit : Crossing.contest R) (i : Corner) :
    defend R b.page (replace b e k i) = if i=k then y else b.row (e i) := by
  unfold replace
  split
  · exact forced_answer b.valid audit side.extra
  exact b.forced audit _

theorem fresh (side : Middle b y) (audit : Crossing.contest R) :
    output b e k (defend R b.page)=stored b e := by
  funext i j
  apply Bool.eq_iff_iff.mpr
  rw [output,decide_eq_true_iff,measured b e k side audit,old,replace]
  by_cases h : i=k
  · subst i
    rw [ite_eq_left rfl]
    by_cases a : j=k
    · subst j
      rw [ite_eq_left rfl]
      exact iff_of_false ((side.extra.2.2 _ side.extra.2.1).mpr rfl) (not_not.mpr rfl)
    rw [ite_eq_right a]
    exact iff_of_true (side.base.pass _) (Ne.symm a)
  rw [ite_eq_right h,cell]
  by_cases z : j=k
  · subst j
    rw [ite_eq_left rfl]
    exact iff_of_true (Ne.symm (side.outside _)) h
  rw [ite_eq_right z,ne_eq,b.distinct.eq_iff,e.injective.eq_iff]
  exact ⟨Ne.symm,Ne.symm⟩

theorem blind {p : Dialogue Bool r h} (ok : Fits b Finset.univ p)
    (same : p.call b.base=b.row (e k)) : output b e k p.call=frozen b e k := by
  funext i j
  have value : p.call (replace b e k j)=b.row (e j) := by
    unfold replace
    split
    · next h => rwa [h]
    exact ok _ (Finset.mem_univ _)
  rw [output,frozen,value]

theorem corrected (side : Middle b y) (audit : Crossing.contest R)
    {p : Dialogue Bool r h} (good : Joint b Finset.univ R p) :
    output b e k p.call=stored b e := by
  rw [←fresh b e k side audit]
  funext i j
  have atJ : p.call (replace b e k j)=defend R b.page (replace b e k j) := by
    unfold replace
    split
    · exact good.1
    exact good.2 _ (Finset.mem_univ _)
  rw [output,output,atJ]

theorem single_trace (G : Panel) (v : Corner × Corner) (sign : ℕ → Bool) (n : ℕ) :
    trace G (fun _ => v) sign n =
      if sign 0=sign n then G else overlay G (pulse v) := by
  induction n with
  | zero => rw [trace,ite_eq_left rfl]
  | succ n ih =>
    rw [trace,ih]
    have cancel : overlay (overlay G (pulse v)) (pulse v)=G := by
      funext i j
      exact (by decide : ∀ a b, bitXor (bitXor a b) b=a) _ _
    cases sign 0 <;> cases sign n <;> cases sign (n+1) <;> simp [cancel]

theorem ring_trace (center : Center b) (cycle : Feedback.Native.Ring w A R)
    (labels : Fin w → Bool) :
    trace (stored b e) (fun _ => (k,k)) (signAt cycle labels) cycle.n=frozen b e k := by
  rw [single_trace,opposite,toggle_one b e k center]
  cases signAt cycle labels 0 <;> rfl

end
end CoastlineQ.Own.Cube.Fold
#print axioms CoastlineQ.Own.Cube.Fold.toggle_one
#print axioms CoastlineQ.Own.Cube.Fold.ring_trace
#print axioms CoastlineQ.Own.Cube.Fold.fresh
#print axioms CoastlineQ.Own.Cube.Fold.corrected
