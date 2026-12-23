import VLAnchorCode

/-! A single actual FP witness selector on a P set containing all
expanded inputs. It is not given the original SAT input or the tag size. -/
namespace VerifierLift.Anchor
noncomputable section
open scoped Classical
open Complexity Complexity.SAT BarrierRoundTrip
open Source (Word)

def fixed (i : ℕ) : Word := List.replicate i false ++ Pinned.easy
def accepts (y : Word) (i : ℕ) := ThreeSAT.Witness y (fixed i)
def ballot (z : Word) := accepts (pairFst z) (pairSnd z).length
def locate (y : Word) := (List.range (y.length+1)).findIdx
  (fun i => decide (ballot (pair y (List.replicate i true))))
def solve (y : Word) := fixed (locate y)
def visible : Language := {y | ThreeSAT.Witness y (solve y)}

theorem fixed_fp {n : Word → ℕ} (hn : UnaryFn n) : (fun z => fixed (n z)) ∈ FP :=
  Cobham.appendFn_mem_FP (hn.replicate_mem_FP false) (constFn_mem_FP Pinned.easy)

theorem ballot_fp : FPPred ballot := by
  have v : FPPred (fun z => z ∈ pairLang ThreeSAT.Witness) :=
    exists_decisionFn_of_mem_P ThreeSAT.pairLang_witness_mem_P
  exact (v.comp (mem_FP_pair pairFst_mem_FP (fixed_fp UnaryFn.index))).of_iff
    (fun _ => mem_pairLang_pair _ _ _)

theorem locate_fp : UnaryFn locate :=
  ((UnaryFn.length id_mem_FP).add (UnaryFn.const 1)).find ballot_fp

theorem solve_fp : solve ∈ FP := fixed_fp locate_fp

theorem visible_P : visible ∈ P := by
  have eq : visible = (fun y => pair y (solve y)) ⁻¹' pairLang ThreeSAT.Witness :=
    Set.ext (fun y => (mem_pairLang_pair ThreeSAT.Witness y (solve y)).symm)
  rw [eq]
  exact mem_P_preimage (mem_FP_pair id_mem_FP solve_fp) ThreeSAT.pairLang_witness_mem_P

theorem choice {y : Word} {i : ℕ} (le : i≤y.length) (ok : accepts y i) : y∈visible := by
  let g := fun j => decide (ballot (pair y (List.replicate j true)))
  have good (j) : g j=true ↔ accepts y j := by
    simp only [g,decide_eq_true_eq,ballot,pairFst_pair,pairSnd_pair,List.length_replicate]
  have ne : ∃ j ∈ List.range (y.length+1), g j=true :=
    ⟨i,List.mem_range.mpr (Nat.lt_succ_of_le le),(good _).mpr ok⟩
  have hit := List.findIdx_getElem (w:=List.findIdx_lt_length_of_exists ne)
  rw [List.getElem_range] at hit
  exact (good (locate y)).mp hit

theorem included (m : ℕ) (x : Word) : board m x ∈ visible := by
  have space := ample m x
  apply choice (i:=m) (by omega)
  exact trivial_yes (t:=List.replicate m false) x List.length_replicate

theorem inhabited {y : Word} (h : y∈visible) : y∈ThreeSAT.language :=
  (ThreeSAT.mem_language_iff_witness _).mpr ⟨_,h⟩

end
end VerifierLift.Anchor
