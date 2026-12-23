import PaperSeparator

/-! If the middle is itself a representative of the same K15
spectrum, a genuine internal bit suffices, even at unequal lengths:
the terminal marker and fixed two-bit address prevent a prefix. -/
namespace Elevator.Paper.Spectrum
open Complexity Complexity.SAT BarrierRoundTrip
open scoped Classical
noncomputable section

theorem prefix_same {y z a : W} (v : Static.valid y a) (w : Static.valid z a)
    (sub : y <+: z) : y=z := by
  obtain ⟨s,h⟩ := sub
  have eq : pair (pairFst y) (List.replicate a.length true ++ s) =
      pair (pairFst z) (List.replicate a.length true) := by
    rw [w.1]
    have e : pair (pairFst y) (List.replicate a.length true ++ s)=
        pair (pairFst y) (List.replicate a.length true) ++ s := (List.append_assoc _ _ _).symm
    rw [e,v.1,h]
  have fst := (pair_inj eq).1
  exact v.1.symm.trans ((congrArg (fun p => pair p (List.replicate a.length true)) fst).trans w.1)

theorem first_shorter {y z : W} (le : y.length≤z.length)
    (p : ∀ i, i<y.length → i<z.length → y[i]?=z[i]?) : y <+: z := by
  apply List.prefix_iff_eq_take.mpr
  apply List.ext_getElem (by rw [List.length_take,min_eq_left le])
  intro i a b
  rw [List.getElem_take]
  have j := p i a (a.trans_le le)
  rw [List.getElem?_eq_getElem a,List.getElem?_eq_getElem (a.trans_le le)] at j
  exact Option.some.inj j

theorem between {y z a : W} (v : Static.valid y a) (w : Static.valid z a) (ne : y≠z) :
    ∃ j : ℕ, j<y.length ∧ j<z.length ∧ y[j]?≠z[j]? := by
  by_contra! same
  rcases le_total y.length z.length with l|l
  · exact ne (prefix_same v w (first_shorter l same))
  · exact ne (prefix_same w v (first_shorter l fun i p q => (same i q p).symm)).symm

def Retains (C : W → W) := ∀ y, Same y (C y)

theorem internal {C : W → W} (h : Exact C) (save : Retains C) :
    ∃ (j : ℕ) (bit : Bool), ∀ b φ, j<(C (Screen.board b φ)).length ∧
      ((C (Screen.board b φ))[j]?=some bit ↔ Screen.board b φ∈Circuit.closed) := by
  have a : Static.valid (C A) [false,false] :=
    (legal (save A) _).mp (Screen.table false _ rfl).1
  have b : Static.valid (C B) [false,false] :=
    (legal (save B) _).mp (Screen.table true _ rfl).1
  obtain ⟨j,l,r,d⟩ := between a b (different h)
  refine ⟨j,(C A)[j]'l,fun u φ => ?_⟩
  obtain ⟨pos,neg⟩ := two h u φ
  by_cases yes : Screen.board u φ∈Circuit.closed
  · rw [pos.mpr yes]
    exact ⟨l,iff_of_true (List.getElem?_eq_getElem l) yes⟩
  · rw [neg.mpr yes]
    exact ⟨r,iff_of_false (fun e => d ((List.getElem?_eq_getElem l).trans e.symm)) yes⟩

theorem one_position :
    ∃ (j : ℕ) (bit : Bool), ∀ b φ, j<(fold (Screen.board b φ)).length ∧
      ((fold (Screen.board b φ))[j]?=some bit ↔ Screen.board b φ∈Circuit.closed) :=
  internal canonical represents

end
end Elevator.Paper.Spectrum
#print axioms Elevator.Paper.Spectrum.internal
#print axioms Elevator.Paper.Spectrum.one_position
