import OwnCubeBundleGame

/-! A deterministic run with no preselected core. It ends at a
literal minimal obstruction. The bound on the number of iterations
is exponential in the row width; only each update is polynomial in
its actual, growing, input. -/
namespace CoastlineQ.Own.Cube.Bundle
open Complexity
open KnotRoundTrip.Next Feedback.Native
open FinalWeave.Cube
open scoped Classical
noncomputable section

variable {p c : W} {D H : W → W} {S : List W} {n : ℕ}

def run (D H : W → W) (p : W) : ℕ → List W
  | 0 => []
  | n+1 => next D H p (run D H p n)

structure Position (p : W) (n : ℕ) (S : List W) : Prop where
  ext : Extend p S
  distinct : S.Nodup
  size : S.length≤n
  active : ¬Core p S.toFinset → S.length=n

theorem Position.advance (pos : Position p n S) (pick : chooses D) (step : Preserves H) :
    Position p (n+1) (next D H p S) := by
  rw [next]
  by_cases done : Core p S.toFinset
  · rw [ite_eq_right (mt (legal pick pos.ext).mp (not_not.mpr done))]
    exact ⟨pos.ext,pos.distinct,pos.size.trans (Nat.le_succ _),fun g => (g done).elim⟩
  rw [ite_eq_left ((legal pick pos.ext).mpr done)]
  obtain ⟨_,_,new,keep⟩ := forward pick step pos.ext done
  have count : (facing D H p S::S).length=n+1 := by rw [List.length_cons,pos.active done]
  exact ⟨keep,List.nodup_cons.mpr ⟨new,pos.distinct⟩,count.le,fun _ => count⟩

theorem position (pick : chooses D) (step : Preserves H) (valid : p∈Shore.dom) (no : p∉Shore.Q)
    (n : ℕ) : Position p n (run D H p n) := by
  induction n with
  | zero =>
    obtain ⟨T,core⟩ := core_exists valid no
    exact ⟨⟨T,core,by simp [run]⟩,List.nodup_nil,le_rfl,fun _ => rfl⟩
  | succ n ih => exact ih.advance pick step

set_option maxHeartbeats 650000 in
theorem Position.cap (pos : Position p n S) : S.length≤2^Shore.width p := by
  have sub : S.toFinset⊆Coast.Native.words (Shore.width p) := by
    intro z m
    exact (Coast.Native.words_iff (Shore.width p) z).mpr (pos.ext.typed z (List.mem_toFinset.mp m))
  have card := Finset.card_le_card sub
  rw [List.toFinset_card_of_nodup pos.distinct,Cylinder.card] at card
  exact card

theorem Position.done (pos : Position p n S) (pick : chooses D) (step : Preserves H)
    (large : 2^Shore.width p≤n) : Core p S.toFinset := by
  by_contra no
  have h := (pos.advance pick step).cap
  rw [next,ite_eq_left ((legal pick pos.ext).mpr no),List.length_cons,pos.active no] at h
  omega

theorem grows (D H : W → W) (p : W) (m n : ℕ) (le : m≤n) :
    (run D H p m).toFinset ⊆ (run D H p n).toFinset := by
  induction n,le using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    rw [show run D H p (j+1)=next D H p (run D H p j) from rfl,next]
    split
    · rw [List.toFinset_cons]
      exact ih.trans (Finset.subset_insert _ _)
    exact ih

def last (D H : W → W) (p : W) := run D H p (2^Shore.width p)
def selected (D H : W → W) (p : W) := (last D H p).toFinset

theorem finished (pick : chooses D) (step : Preserves H) (valid : p∈Shore.dom) (no : p∉Shore.Q) :
    Core p (selected D H p) :=
  (position pick step valid no _).done pick step le_rfl

theorem common (pick : chooses D) (step : Preserves H) (valid : p∈Shore.dom) (no : p∉Shore.Q)
    (n : ℕ) : (run D H p n).toFinset⊆selected D H p := by
  rcases le_total n (2^Shore.width p) with h|h
  · exact grows _ _ _ _ _ h
  have core := (position pick step valid no n).done pick step h
  exact (antichain (finished pick step valid no) core (grows D H p _ _ h)).ge

theorem actual_run (pick : chooses D) (step : Preserves H)
    (valid : p∈Shore.dom) (no : p∉Shore.Q) (n : ℕ) :
    updater D H (pack p (run D H p n))=pack p (run D H p (n+1)) :=
  actual D H (position pick step valid no n).ext.typed

theorem stop_iff (pick : chooses D) (step : Preserves H)
    (valid : p∈Shore.dom) (no : p∉Shore.Q) (n : ℕ) :
    Core p (run D H p n).toFinset ↔ run D H p (n+1)=run D H p n := by
  have link := legal pick (position pick step valid no n).ext
  let S := run D H p n
  change Core p S.toFinset ↔ next D H p S=S
  rw [next]
  split
  · next h => exact iff_of_false (link.mp h) (by intro e;have a := congrArg List.length e;simp at a)
  next h => exact iff_of_true (Classical.byContradiction (mt link.mpr h)) rfl

theorem after (pick : chooses D) (step : Preserves H)
    (valid : p∈Shore.dom) (no : p∉Shore.Q) (c : W) (fee : c.length≤p.length^3) :
    ¬demand p c (output H p (last D H p) c) ∧ output H p (last D H p) c∈selected D H p := by
  obtain ⟨bad,mem⟩ := endpoint (S:=last D H p) step (finished pick step valid no) fee
  exact ⟨bad,List.mem_toFinset.mpr mem⟩

end
end CoastlineQ.Own.Cube.Bundle
#print axioms CoastlineQ.Own.Cube.Bundle.finished
#print axioms CoastlineQ.Own.Cube.Bundle.common
#print axioms CoastlineQ.Own.Cube.Bundle.actual_run
#print axioms CoastlineQ.Own.Cube.Bundle.after
