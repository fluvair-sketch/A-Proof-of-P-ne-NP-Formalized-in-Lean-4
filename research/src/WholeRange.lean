import WholeHull

/-! Every finite data column is attained without an outside job
argument. It is the actual list of forced ones of a satisfiable
literal source formula. This supplies the positive hard family. -/
namespace KnotRoundTrip.Next.Overall
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Elevator.Middle (board jobs col asks)
open scoped Classical
noncomputable section
variable {x y z w v : W} {i j k n : ℕ} {a : TotalAssignment} {d b : Bool}

def fixed (w : W) := print w (w.map Bool.not)
def source (w : W) := hull (fixed w)
theorem fixed_fp : fixed∈FP := by
  have h : (fun w : W => w.map Bool.not)∈FP := by
    have v := RowCodec.flatMap_mem_FP (fun b => [!b])
    refine mem_FP_of_eq v fun z => ?_
    induction z with
    | nil => rfl
    | cons a z ih => simp [ih]
  exact print_fp id_mem_FP h
theorem source_fp : source∈FP := mem_FP_comp fixed_fp base_fp

theorem fixed_length (w : W) : N (fixed w)=w.length := congrArg List.length (actual w _).1
theorem known_true (w : W) (h : i<w.length) :
    observed (fixed w) i b ↔ b=w[i] := by
  rw [observed,fixed]
  cases b
  · rw [(actual _ _).1]
    simp [Assignment.get,h]
  rw [(actual _ _).2]
  simp [Assignment.get,h]
theorem columns (w : W) (a : TotalAssignment) :
    legal (fixed w) a ↔ ∀ i, ∀ h : i<w.length, a i=w[i] := by
  unfold legal
  rw [fixed_length]
  exact forall_congr' fun _ => forall_congr' fun h => known_true _ h

theorem base_ok (w : W) : legal (fixed w) (Assignment.get w) :=
  (columns _ _).mpr fun i h => by simp [Assignment.get,h]
theorem yes (w : W) : source w∈ThreeSAT.language := (hull_truth _).mpr (possible (base_ok w))
theorem table (w : W) (i : ℕ) (b : Bool) :
    supported (source w) i b ↔ (∀ h : i<w.length, b=w[i]) := by
  rw [source,hull,semantic (typed _)]
  constructor
  · rintro ⟨a,l,rfl⟩
    exact (columns _ _).mp ((rows _ _).mp l) i
  intro f
  let v := Function.update (Assignment.get w) i b
  refine ⟨v,(rows _ _).mpr ((columns _ _).mpr ?_),Function.update_self _ _ _⟩
  intro j l
  by_cases e : j=i
  · subst j;rw [show v i=b from Function.update_self _ _ _];exact f l
  rw [show v j=Assignment.get w j from Function.update_of_ne e _ _]
  simp [Assignment.get,l]
theorem exact_size (w : W) : count (source w)=w.length := by
  have t := yes w
  refine le_antisymm (least t (fun i u b => (table w i b).mpr
    (fun v => (not_lt_of_ge u v).elim))) ?_
  by_contra! h
  have k (b) := (table w (count (source w)) b).mp (invisible t _ le_rfl b) h
  exact Bool.false_ne_true ((k false).trans (k true).symm)

theorem bits (w : W) (b : Bool) :
    column b (source w)=if b then w.map Bool.not else w := by
  apply List.ext_getElem
  · rw [shape,exact_size];split <;> simp
  intro i t _
  have u : i<w.length := t.trans_eq ((shape _ _).trans (exact_size w))
  simp only [column,Assignment.ofFn,List.getElem_map,List.getElem_range]
  have q : supported (source w) i b ↔ b=w[i] :=
    (table w i b).trans ⟨fun f => f u,fun e _ => e⟩
  cases b <;> simp [q]
theorem hit (w : W) : compress (source w)=fixed w := by
  rw [compress,bits,bits];rfl
theorem clear (w : W) : Spot.on (fixed w) ↔ w∈SAT.language := by
  rw [←hit,phase,bits]
  exact and_iff_right (yes w)
theorem varied (w : W) (d : Bool) :
    Square.emit d (compress (source w))∈ThreeSAT.language ∧
    (Filling.differs (Square.form true (compress (source w))) 0 ↔ w∈SAT.language) := by
  rw [Square.truth,verdict,Square.activator,hit,clear]
  exact ⟨yes _,Iff.rfl⟩
end
end KnotRoundTrip.Next.Overall
