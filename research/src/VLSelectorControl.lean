import VLDynamic

/-!
The dynamic gate cutoff is not automatic from FP. One fixed actual
FP function succeeds on the entire stamped cube at every scale and
must itself exceed the small-gate threshold. This also tests the
sharpness of any attempt to derive low multiplicative cost from the
mere existence of a time bound.
-/
namespace VerifierLift.Dynamic
noncomputable section
open scoped Classical
open Complexity Complexity.SAT
open Source (Word)
open VerifierLift.Registers
open VerifierLift.Control (cubeWord)
variable {m k L q : ℕ}

theorem tag_matches (v : Bits m) :
    Range.Copy (cubeWord v) (cubeWord v) := by
  refine ⟨rfl,fun w => ⟨And.right,fun valid => ⟨?_,valid⟩⟩⟩
  exact Range.contains ((Control.cube_easy v).mpr (Control.cube_evidence v
    ((ThreeSAT.mem_language_iff_witness _).mpr ⟨w,valid⟩)))

theorem correct_tagged (v : Bits m) (nz : v ≠ 0) :
    ThreeSAT.Witness (cubeWord v) (Range.pick (cubeWord v)) :=
  Range.contains ((Control.cube_easy v).mpr nz)

def picked (m : ℕ) (_ : Unit) (v : Bits m) := Range.pick (cubeWord v)
def cropped (m : ℕ) (_ : Unit) (v : Bits m) :=
  (Range.pick (cubeWord v)).take ((encoded v).length+1)

theorem same_outputs (j : Unit) (r : Row) (i : Fin m) :
    Search.out (cropped m j) r i = Search.out (picked m j) r i := by
  funext v
  let a : Addr m := fun _ => i
  have bound : pos (x r i) < (exampleWord a).length := by
    rw [exampleWord,List.length_ofFn]
    exact (Fintype.equivFin (Var m) (x r i)).isLt
  have short := (bound.trans_le (fits v a)).trans (Nat.lt_succ_self _)
  exact congrArg (fun t : Bool => if t then (1:Parity.F) else 0)
    (Assignment.get_take (Range.pick (cubeWord v)) (pos (x r i)) ((encoded v).length+1) short)

theorem same_solution (v : Bits m) (nz : v ≠ 0) :
    ThreeSAT.Witness (encoded v) (cropped m () v) := by
  have ok := correct_tagged v nz
  exact (Control.clipped (form_ok v) (Control.menu m) _
    (ThreeSAT.witness_length_le _ _ ok)).mp ok

theorem control_lower (h : Search.JointSize (picked m) k) : m^3 ≤ k+4 := by
  obtain ⟨n,le,G,built,all⟩ := h
  have c : Search.JointSize (cropped m) k := by
    refine ⟨n,le,G,built,fun j r i => ?_⟩
    rw [same_outputs]
    exact all j r i
  simpa using Search.lower c (fun v nz => ⟨(),same_solution v nz⟩)

theorem control (m L : ℕ) :
    Range.pick ∈ FP ∧
    (∀ v : Bits m, v ≠ 0 → ThreeSAT.Witness (cubeWord v) (Range.pick (cubeWord v))) ∧
    (∀ k, FromInputs (fun v : Bits m => Hybrid.tape L (cubeWord v)) (picked m) k →
      m^3 ≤ k+4) :=
  ⟨Range.fp,correct_tagged,fun _ bound =>
    control_lower (restrict (Control.cube_affine m L) bound)⟩

theorem fixed_triple (hq : 3 ≤ q) (v : Bits m) :
    Bank.Discount q Bank.direct Bank.direct Bank.direct (cubeWord v) := by
  let x := cubeWord v
  have eq : Bank.wanted x = Bank.bank x x .main := by
    funext a
    cases a with
    | none => rfl
    | some w => exact propext ((tag_matches v).2 w.val).symm
  refine ⟨.main,.full,.checked,1,0,0,by norm_num,?_,?_⟩
  · norm_num [Triple.variation]
    linarith [(Triple.small hq).2]
  · intro w i j
    refine ⟨0,?_⟩
    change |Bank.goal x w i j - (1 * Bank.row x x .main w i j + 0 * _ + 0 * _) -
      (2:ℝ)^q * ((0:ℤ):ℝ)| ≤ _
    simp only [Bank.goal,Bank.row,eq,one_mul,zero_mul,add_zero,sub_self,Int.cast_zero,
      mul_zero,abs_zero]
    exact (Triple.small hq).1.le

end
end VerifierLift.Dynamic
