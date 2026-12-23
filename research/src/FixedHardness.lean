import LiftFP
import LiftSound
import LiftBoard

/-! A fixed level can contain an NP-hard language. This differs from
having a nonempty board language at every level. No algorithm is given
the original satisfying assignment during the reduction. -/
namespace BarrierRoundTrip.Lift
open Complexity Complexity.SAT
open SecondExchange (Square)
open FixedTests (packed)
open scoped Classical

theorem exact_square (φ : CNF) (yes : φ.encode ∈ ThreeSAT.language) :
    ∃ p : W, p.length = offset φ.encode.length ∧
      ∀ k, Square k (root φ) (rows p) ↔ k ≤ 2 := by
  obtain ⟨p,hp,ok⟩ := prefix_family φ yes
  have good := build φ p (Nat.size (target φ.encode.length)+3)
    (by rw [hp,offset];omega) (by rw [hp];exact length_power φ) ok
  exact ⟨p,hp,fun k => ⟨fun sq => le_of_not_gt (fun h => expires φ p h sq),
    fun le => SecondExchange.weaken le good⟩⟩

theorem square_sound (φ : CNF) (shape : φ.Is3CNF) {k : ℕ}
    {B : SecondExchange.Panel 7} (sq : Square k (root φ) B) :
    φ.encode ∈ ThreeSAT.language := by
  obtain ⟨w,hw,_⟩ := ((sq.1 none).2 none).mpr rfl
  exact back_to_sat φ shape ⟨w,hw,List.nil_prefix⟩

theorem typed {k : ℕ} (le : k ≤ 2) (φ : CNF) (shape : φ.Is3CNF) :
    packedCode φ.encode ∈ Board.language k ↔ φ.encode ∈ ThreeSAT.language := by
  have eq : packedCode φ.encode = packed (root φ) := by
    unfold packedCode packed root
    rw [encode_padded]
  rw [eq,Board.packed_iff]
  constructor
  · rintro ⟨_,h⟩;exact square_sound φ shape h
  · intro h
    obtain ⟨p,_,ok⟩ := exact_square φ h
    exact ⟨_,(ok k).mpr le⟩

/-- The library transformation produces a real exact 3-CNF, also on
malformed original words where it chooses its unsatisfiable fallback. -/
theorem canonical (z : W) : ∃ φ : CNF, ThreeSAT.reduction z = φ.encode ∧ φ.Is3CNF := by
  cases e : CNF.decode? z with
  | none =>
    exact ⟨ThreeSAT.falseFormula,by simp only [ThreeSAT.reduction,e,ThreeSAT.fallbackEncoding],
      ThreeSAT.falseFormula_is3CNF⟩
  | some φ =>
    exact ⟨(CNF.to3Aux (z.length+1) φ).1,by simp only [ThreeSAT.reduction,e],
      CNF.to3Aux_is3CNF _ _⟩

def reduce (z : W) : W := packedCode (ThreeSAT.reduction z)

theorem reduce_fp : reduce ∈ FP := mem_FP_comp ThreeSAT.reduction_mem_FP packed_fp

theorem length_reduce (z : W) : (reduce z).length ≤ 164 * (96*(z.length+1)^2) + 654 :=
  (packed_linear _).trans (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (ThreeSAT.reduction_length_le z)) _)

theorem reduce_iff {k : ℕ} (le : k ≤ 2) (z : W) :
    z ∈ SAT.language ↔ reduce z ∈ Board.language k := by
  have h : z ∈ SAT.language ↔ ThreeSAT.reduction z ∈ ThreeSAT.language :=
    ThreeSAT.mem_language_iff_reduction_mem z
  obtain ⟨φ,e,ok⟩ := canonical z
  rw [reduce,h,e]
  exact (typed le φ ok).symm

theorem hard {k : ℕ} (le : k ≤ 2) : NPHard (Board.language k) :=
  SAT.NPHard_language.of_reduction ⟨reduce,reduce_fp,reduce_iff le⟩

theorem fixed_decision_iff :
    Board.language 2 ∈ P ↔ P = NP :=
  ⟨(hard le_rfl).P_eq_NP_of_mem_P,fun h => Board.decidable_after_return h 2⟩

theorem fixed_result :
    NPHard (Board.language 2) ∧ Board.language 2 ∈ SigmaP 2 ∧
      ((Board.language 2 ∈ P) ↔ P = NP) ∧ (Board.language 2).Infinite :=
  ⟨hard le_rfl,Board.in_sigma_two 2,fixed_decision_iff,RealBoards.infinitely_many⟩

end BarrierRoundTrip.Lift

#print axioms BarrierRoundTrip.Lift.exact_square
#print axioms BarrierRoundTrip.Lift.reduce_fp
#print axioms BarrierRoundTrip.Lift.length_reduce
#print axioms BarrierRoundTrip.Lift.reduce_iff
#print axioms BarrierRoundTrip.Lift.fixed_result
