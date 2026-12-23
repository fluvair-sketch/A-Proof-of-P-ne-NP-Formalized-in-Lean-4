import VLTripleCore
import VLUniformRange

/-!
Two auxiliary rows have an explicit, permanently valid marker.
A fixed integer operation recovers the original verifier from three
FP-solvable rows. Equality at 3-4ε uses coefficients of dyadic height q.
-/
namespace VerifierLift.Bank
noncomputable section
open scoped Classical
open Complexity Complexity.SAT
open Source (Word Domain)
open VerifierLift.Triple

inductive Tag where
  | main | full | checked
  deriving DecidableEq

instance : Fintype Tag := ⟨{.main,.full,.checked},by intro t;cases t <;> simp⟩

abbrev Address (x : Word) := Option (Domain x)

def wanted (x : Word) : Address x → Prop
  | none => False
  | some w => ThreeSAT.Witness x w.val

/-- Each row lives on the same named addresses as the original
verifier, plus one distinguished marker (none). -/
def bank (x y : Word) : Tag → Address x → Prop
  | .main,none => False
  | .main,some w => Range.R y w.val
  | .full,none => True
  | .full,some w => ThreeSAT.Witness y w.val
  | .checked,none => True
  | .checked,some w => Range.R y w.val

def goal (x : Word) := tensor (wanted x)
def row (x y : Word) (t : Tag) := tensor (bank x y t)

theorem extra_signal (x : Word) : (∃ a, wanted x a) ↔ x ∈ ThreeSAT.language := by
  rw [← Source.live]
  constructor
  · rintro ⟨_|w,h⟩
    · contradiction
    · exact ⟨w,h⟩
  · exact fun ⟨w,h⟩ => ⟨some w,h⟩

theorem whole_price (x : Word) {q : ℕ} (hq : 15 ≤ q) :
    IsLeast {n | Pay (goal x) q n} (q*(if x ∈ ThreeSAT.language then 20 else 19)) := by
  have lo := exact_price (wanted x) hq
  rw [optimum,flag,extra_signal] at lo
  split at lo
  · next yes => rw [ite_eq_left yes];exact lo
  · next no => rw [ite_eq_right no];exact lo

/-- In the main row, the one FP word Range.pick suffices. On either
other row, the fixed marker is already a witness. -/
theorem simple (x : Word) :
    ((∃ a, bank x x .main a) ↔ x ∈ Range.D) ∧
    bank x x .full none ∧ bank x x .checked none := by
  refine ⟨⟨?_,?_⟩,trivial,trivial⟩
  · rintro ⟨_|a,h⟩
    · contradiction
    exact h.1
  · intro ok
    obtain ⟨a,ha⟩ := (Range.selected _).mp ok
    exact ⟨some a,ha⟩

/-- The change of basis on the label port is [[1,1,-1],[0,1,0],[0,0,1]].
It neither searches the candidates nor reads a truth bit for the source. -/
theorem exact_mix (x : Word) :
    goal x = row x x .main + row x x .full - row x x .checked := by
  funext w
  rw [Pi.sub_apply,Pi.add_apply]
  rcases w with (_|_)|(_|u)
  · exact (add_sub_cancel_right _ _).symm
  · exact (add_sub_cancel_right _ _).symm
  · exact (add_sub_cancel_right _ _).symm
  · exact (add_sub_cancel_left _ _).symm

theorem inverse_mix (x : Word) :
    row x x .main = goal x - row x x .full + row x x .checked := by
  rw [exact_mix]
  abel

private theorem bits {U : Type} (V : U → Prop) (w : Choice U) (i j : Carrier) :
    tensor V w i j = 0 ∨ tensor V w i j = 1 := by
  rcases w with (_|_)|w
  · rw [tensor,Matrix.one_apply];split <;> simp
  · simp only [tensor,pin,Matrix.of_apply]
    split <;> simp
  · rw [tensor]
    split
    · simp only [swapM,Matrix.of_apply];split <;> simp
    · rw [Matrix.one_apply];split <;> simp

/-- The critical value is achieved, including the candidate marker.
The aggregate error is exactly ε times the difference of two 0/1 rows. -/
theorem boundary {q : ℕ} (hq : 3 ≤ q) (x : Word) :
    let ε := error q
    (1-ε)+(1-ε)+(2*ε-1) = 1 ∧
    variation (1-ε) (1-ε) (2*ε-1) = 3-4*ε ∧
    Close q (goal x) (row x x .main) (row x x .full) (row x x .checked)
      (1-ε) (1-ε) (2*ε-1) := by
  dsimp only
  obtain ⟨pos,le⟩ := small hq
  refine ⟨by ring,?_,?_⟩
  · rw [variation,abs_of_nonneg (by linarith : 0 ≤ 1-error q),
      abs_of_nonpos (by linarith : 2*error q-1 ≤ 0)]
    ring
  · intro w i j
    refine ⟨0,?_⟩
    let A := row x x .main w i j
    let B := row x x .full w i j
    let C := row x x .checked w i j
    let T := goal x w i j
    have identity : T = A+B-C := by
      unfold T A B C
      rw [exact_mix,Pi.sub_apply,Pi.add_apply,Matrix.sub_apply,Matrix.add_apply]
    have tt : T = 0 ∨ T = 1 := bits _ _ _ _
    have cc : C = 0 ∨ C = 1 := bits _ _ _ _
    have diff : |T-C| ≤ 1 := by
      rcases tt with t|t <;> rcases cc with c|c <;> norm_num [t,c]
    change |T - ((1-error q)*A + (1-error q)*B + (2*error q-1)*C) - _| ≤ _
    rw [Int.cast_zero,mul_zero,sub_zero,
      show T - ((1-error q)*A + (1-error q)*B + (2*error q-1)*C) = error q * (T-C)
        by rw [identity];ring,abs_mul,abs_of_pos pos]
    exact mul_le_of_le_one_right pos.le diff

theorem dyadic_boundary (q : ℕ) :
    Grid (2^q) 1 (1-error q) ∧ Grid (2^q) 1 (2*error q-1) := by
  have e : (2:ℝ)^q * error q = 1 := by
    unfold error
    rw [← mul_div_assoc,mul_one,div_self (by positivity)]
  constructor
  · exact ⟨(2:ℤ)^q-1,by rw [mul_sub,e];push_cast;ring⟩
  · exact ⟨2-(2:ℤ)^q,by rw [mul_sub,mul_left_comm,e];push_cast;ring⟩

end
end VerifierLift.Bank
