import VLBatchUpper
import VLProbes
import VLRectTest

/-!
A single flattening sends the full four-way table to I_(19+r).
Subtract a fixed rejecting row and the A slice exactly once.
The two triangular bases are dual by subset inversion.
-/
namespace VerifierLift.Zeta
noncomputable section
open scoped Classical
open Complexity Complexity.SAT
open Tables (Index)
open DefectTensor (Axis)
variable {L : ℕ}

abbrev Out (L : ℕ) := Carrier ⊕ Key L
def blank (L : ℕ) : Axis L := fun _ => true
def rowAt : Out L → Carrier
  | .inl i => i
  | .inr _ => .inr ((),false)
def colAt : Out L → Carrier
  | .inl j => j
  | .inr _ => .inr ((),true)
def rowObs : Out L → Obs (Axis L)
  | .inl _ => Obs.point (blank L)
  | .inr s => (A s).diff ((A s).along (fun _ => blank L))
def colObs : Out L → Obs (Choice (Index L))
  | .inl _ => Obs.point (.inl false)
  | .inr t => ((B t).along (fun w => .inr w)).diff ((B t).along (fun _ => .inl false))

def test (L : ℕ) : Rect Carrier (Axis L) (Choice (Index L)) (Out L) :=
  ⟨rowAt,colAt,rowObs,colObs⟩

theorem out_card (L : ℕ) : Fintype.card (Out L) = dimension L := by
  unfold Out dimension
  rw [Fintype.card_sum,size19,Fintype.card_coe]

theorem a_slice (x : Axis L) : full L (x,.inl false) = 1 := rfl

theorem no (h : 0 < L) (w : Index L) : full L (blank L,.inr w) = 1 := by
  have eq : List.ofFn (blank L) = List.replicate L true := List.ofFn_const L true
  have bad : ¬ ThreeSAT.Witness (List.ofFn (blank L)) w.val := by
    intro ok
    exact Range.invalid h (eq ▸ (ThreeSAT.mem_language_iff_witness _).mpr ⟨w.val,ok⟩)
  simp [full,Batch.panel,Range.atLength,tensor,bad]

theorem coordinate (x : Axis L) (w : Index L) :
    full L (x,.inr w) (.inr ((),false)) (.inr ((),true)) = eval x w := by
  by_cases h : ThreeSAT.Witness (List.ofFn x) w.val <;>
    simp [full,Batch.panel,Range.atLength,tensor,eval,h,swapM,exchange]

theorem diagonal (h : 0 < L) : (test L).read (full L) = 1 := by
  ext i j
  rw [Rect.score,Matrix.one_apply]
  rcases i with i|s <;> rcases j with j|t
  · simp only [test,colObs,rowObs,rowAt,colAt,Obs.at_point,a_slice,Matrix.one_apply,Sum.inl.injEq]
  · simp only [test,colObs,rowObs,rowAt,colAt,Obs.at_point,Obs.at_diff,Obs.at_along,a_slice,no h]
    simp
  · simp only [test,colObs,rowObs,rowAt,colAt,Obs.at_point,Obs.at_diff,Obs.at_along,a_slice]
    simp
  · have emp (w : Index L) : eval (blank L) w = 0 := by
      rw [← coordinate,no h]
      simp
    simp only [test,colObs,rowObs,rowAt,colAt,Obs.at_diff,Obs.at_along,a_slice,
      coordinate,emp]
    simp only [Matrix.one_apply,Sum.inr.injEq,Prod.mk.injEq,Bool.false_eq_true,and_false,
      ite_false,sub_self]
    have az : (A s).fn (fun _ => 0) = 0 := map_zero _
    have bz : (B t).fn (fun _ => 0) = 0 := map_zero _
    simp only [az,bz,sub_zero,identity]

theorem rank (h : 0 < L) :
    IsLeast {r | Batch.Four (full L) r} (dimension L) := by
  refine ⟨(upper L).1,fun r f => ?_⟩
  simpa only [out_card] using (test L).floor (diagonal h) f

def costs (L q : ℕ) := {k | ∃ a b, Batch.Charged (full L) q a b ∧ k=a+b}

theorem price {q : ℕ} (h : 0 < L) (hq : (test L).Safe q) :
    IsLeast (costs L q) (q*dimension L) := by
  refine ⟨⟨_,_,(upper L).2 q,by rw [dimension,Nat.mul_add]⟩,?_⟩
  rintro _ ⟨a,b,claim,rfl⟩
  simpa only [out_card] using (test L).cost (diagonal h) hq claim

end
end VerifierLift.Zeta
