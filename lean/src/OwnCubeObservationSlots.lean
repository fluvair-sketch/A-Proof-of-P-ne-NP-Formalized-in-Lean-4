import OwnCubeObservationForced
import OwnCubeFaceRead

/-! Exact row positions hit by a run. Replacements affect every
unvisited slot, including a slot whose row also occurs elsewhere.
All counters and the original list length are unchanged. -/
namespace CoastlineQ.Own.Cube.Observation
open Complexity Complexity.TM
open KnotRoundTrip.Next Feedback.Native
open FinalWeave.Cube
open Port PNP.Replay Bundle Context Plate
open Weave.OddCube (Corner)
open scoped Classical
noncomputable section

namespace Slots
variable {p r z : W} {L B S : List W} {a : ℕ} {D : Finset ℕ}

def hit (D : Finset ℕ) (a : ℕ) (r : W) := ∃ j<r.length, a+j∈D

def seen (D : Finset ℕ) : ℕ → List W → Finset W
  | _, [] => ∅
  | a, r::L => if hit D a r then insert r (seen D (a+r.length) L)
      else seen D (a+r.length) L

def fill (D : Finset ℕ) (z : W) : ℕ → List W → List W
  | _, [] => []
  | a, r::L => (if hit D a r then r else z) :: fill D z (a+r.length) L

def gap (D : Finset ℕ) (a : ℕ) (S : List W) :=
  ∃ (L : List W) (r : W) (B : List W),
    S=L++r::B ∧ ¬hit D (a+L.flatten.length) r

theorem present : z∈seen D a S ↔
    ∃ (L : List W) (B : List W), S=L++z::B ∧ hit D (a+L.flatten.length) z := by
  induction S generalizing a with
  | nil =>
    constructor
    · simp [seen]
    rintro ⟨L,B,eq,_⟩
    simp at eq
  | cons r S ih =>
    have step : z∈seen D a (r::S) ↔
        (z=r ∧ hit D a r) ∨ z∈seen D (a+r.length) S := by
      by_cases h : hit D a r <;> simp [seen,h]
    rw [step,ih]
    constructor
    · rintro (⟨rfl,h⟩|⟨L,B,rfl,h⟩)
      · exact ⟨[],S,rfl,by simpa using h⟩
      exact ⟨r::L,B,rfl,by simpa only [List.flatten_cons,List.length_append,Nat.add_assoc] using h⟩
    rintro ⟨_|⟨r',L⟩,B,eq,h⟩
    · have he := (List.cons.inj eq).1
      exact Or.inl ⟨he.symm,by simpa [he] using h⟩
    obtain ⟨rfl,eq'⟩ := List.cons.inj eq
    exact Or.inr ⟨L,B,eq',by simpa only [List.flatten_cons,List.length_append,Nat.add_assoc] using h⟩

theorem subset : seen D a S ⊆ S.toFinset := by
  intro x m
  obtain ⟨L,B,rfl,_⟩ := present.mp m
  simp

theorem all_seen (full : ¬gap D a S) : seen D a S = S.toFinset := by
  refine Finset.Subset.antisymm subset ?_
  intro z m
  obtain ⟨L,B,eq⟩ := List.append_of_mem (List.mem_toFinset.mp m)
  exact present.mpr ⟨L,B,eq,Classical.byContradiction fun off => full ⟨L,z,B,eq,off⟩⟩

@[simp] theorem length (D : Finset ℕ) (z : W) (a : ℕ) (S : List W) :
    (fill D z a S).length=S.length := by
  induction S generalizing a <;> simp_all [fill]

theorem allowed (h : r∈fill D z a S) : r=z ∨ r∈seen D a S := by
  induction S generalizing a with
  | nil => simp [fill] at h
  | cons u S ih =>
    rw [fill,List.mem_cons] at h
    by_cases yes : hit D a u
    · simp only [yes,ite_true] at h
      rw [seen,ite_eq_left yes,Finset.mem_insert]
      rcases h with h|h
      · exact .inr (.inl h)
      exact (ih h).imp_right Or.inr
    rw [seen,ite_eq_right yes]
    simp only [yes,ite_false] at h
    exact h.elim Or.inl ih

theorem included (off : gap D a S) : z∈fill D z a S := by
  obtain ⟨L,r,B,rfl,no⟩ := off
  induction L generalizing a with
  | nil => simp [fill,show ¬hit D a r from by simpa using no]
  | cons u L ih =>
    rw [List.cons_append,fill]
    exact List.mem_cons_of_mem _ (ih (by
      simpa only [List.flatten_cons,List.length_append,Nat.add_assoc] using no))

theorem flat_agree (ok : widthOK p S) (width : z.length=Shore.width p)
    (j : ℕ) (m : a+j∈D) :
    (fill D z a S).flatten[j]?=S.flatten[j]? := by
  induction S generalizing j a with
  | nil => rfl
  | cons x S ih =>
    have w : (if hit D a x then x else z).length=x.length := by
      split
      · rfl
      exact width.trans (ok x (by simp)).symm
    rw [fill,List.flatten_cons,List.flatten_cons]
    by_cases before : j<x.length
    · rw [ite_eq_left (show hit D a x from ⟨j,before,m⟩),
        List.getElem?_append_left before,List.getElem?_append_left before]
    have after := le_of_not_gt before
    rw [List.getElem?_append_right (w.trans_le after),List.getElem?_append_right after,w]
    exact ih (a:=a+x.length) (fun r g => ok r (List.mem_cons_of_mem _ g)) _
      (by rwa [show a+x.length+(j-x.length)=a+j by omega])

theorem part_agree (ok : widthOK p S) (width : z.length=Shore.width p)
    (i : ℕ) (m : i∈D) :
    (Inspect.part (fill D z (Inspect.start S) S))[i]?=(Inspect.part S)[i]? := by
  simp only [Inspect.part,pair,length]
  let F := delimit (List.replicate S.length true)
  by_cases b : i<F.length
  · rw [List.getElem?_append_left b,List.getElem?_append_left b]
  rw [List.getElem?_append_right (le_of_not_gt b),List.getElem?_append_right (le_of_not_gt b)]
  apply flat_agree ok width
  have e : F.length=Inspect.start S := by simp [F,delimit_length,Inspect.start]
  change Inspect.start S+(i-F.length)∈D
  rwa [show Inspect.start S+(i-F.length)=i by omega]

end Slots

end
end CoastlineQ.Own.Cube.Observation
#print axioms CoastlineQ.Own.Cube.Observation.Slots.present
#print axioms CoastlineQ.Own.Cube.Observation.Slots.part_agree
