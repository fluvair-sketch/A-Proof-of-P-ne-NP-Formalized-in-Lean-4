import VLResidueVolume
import VLSharpReplay

/-!
The exact size of an error-free domain, modulo 2^q. Both conditions
use the same integer lift. The proof permits arbitrary separate errors
and requires only the original two aggregate conditions.
-/
namespace VerifierLift.Residue
noncomputable section
open scoped Classical
open LinearMap PNP Replay
variable {I K : Type} [Fintype I] [LinearOrder I] [Fintype K] [DecidableEq K]
  {q h u v E : ℕ}

omit [LinearOrder I] in
theorem sub_send (A B : Matrix I I ℝ) : send q (A-B)=send q A-send q B := by
  apply eq_sub_of_add_eq
  rw [← add_send,sub_add_cancel]

theorem one_send (q : ℕ) : send q (1 : Matrix I I ℝ) = reduce I q := by
  apply LinearMap.ext;intro x
  change proj I q ((1 : Matrix I I ℝ).mulVecLin (emb I x))=proj I q (emb I x)
  rw [Matrix.mulVecLin_one];rfl

omit [LinearOrder I] in
theorem big {G : Matrix I I ℝ} (g : Determinant.Divisible q G) :
    Clear 0 G ∧ send q G=0 := by
  choose w hw using g
  constructor
  · intro i j
    exact ⟨(2:ℤ)^q*w i j,by simp [hw]⟩
  apply LinearMap.ext;intro z
  change proj I q (act G z)=0
  rw [mod0]
  refine ⟨fun i => ∑ j, w i j*z j,?_⟩
  funext i
  change (2^q:ℕ) • ((∑ j, w i j*z j : ℤ):ℝ) = act G z i
  simp only [apply_act,hw,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,Int.cast_sum,
    Int.cast_mul,Finset.mul_sum,mul_assoc]

theorem covers {A B G L : Matrix I I ℝ} (a : Budget q A u) (b : Budget q B v)
    (g : Determinant.Divisible q G) (sum : 1=A+B+G+L)
    (pos : 0 < |(1-L).det|) (small : |(1-L).det| < 2) :
    Nat.card (integers I q) ≤ Nat.card ↥(image q A ⊔ image q B) := by
  obtain ⟨cl,zero⟩ := big g
  obtain ⟨h,hc⟩ := (a.plus b).1
  have eq : 1-L=A+B+G := sub_eq_iff_eq_add.mpr sum
  have c : Clear (0+h) (1-L) := by
    rw [eq,← sub_neg_eq_add (A+B) G]
    exact hc.minus cl.neg
  have z := abs_lower c q pos small
  have sub : image q (1-L) ≤ image q A ⊔ image q B := by
    rw [eq,image,add_send,zero,add_zero,add_send]
    exact LinearMap.range_add_le _ _
  let _ := a.2.1
  let _ := b.2.1
  let _ := finite_sum (image q A) (image q B)
  rw [size]
  exact z.trans (mono sub)

/-- A residue belongs to clean exactly when it has one integer
representative satisfying the two congruences simultaneously. -/
def clean (q : ℕ) (D A B : Matrix I I ℝ) :=
  (ker (send q (1-D-A)) ⊓ ker (send q (D-B))).map (reduce I q)

theorem clean_le (D A B : Matrix I I ℝ) : clean q D A B ≤ integers I q := by
  rintro z ⟨x,_,rfl⟩
  exact ⟨x,rfl⟩

theorem on_clean {D : Matrix I I ℝ} (d : Clear 0 D) (A B : Matrix I I ℝ)
    (z : Space I q) (h : z ∈ clean q D A B) :
    z-descend q d z∈image q A ∧ descend q d z∈image q B := by
  obtain ⟨x,⟨a,b⟩,rfl⟩ := h
  change send q (1-D-A) x = 0 at a
  change send q (D-B) x = 0 at b
  rw [sub_send,sub_send,one_send,LinearMap.sub_apply,LinearMap.sub_apply,sub_eq_zero] at a
  rw [sub_send,LinearMap.sub_apply,sub_eq_zero] at b
  rw [on_input]
  exact ⟨⟨x,a.symm⟩,⟨x,b.symm⟩⟩

theorem charge_card {D A B G L : Matrix I I ℝ}
    (d : Clear 0 D) (nil : D*D=0) (dual : Dual D K)
    (a : Budget q A u) (b : Budget q B v) (g : Determinant.Divisible q G)
    (sum : 1=A+B+G+L) (pos : 0 < |(1-L).det|) (small : |(1-L).det| < 2) :
    Nat.card (clean q D A B) * 2^(q*Fintype.card K) ≤ 2^(u+v) := by
  let _ := a.2.1
  let _ := b.2.1
  let _ := finite_integers I q
  have st : (integers I q).map (descend q d) ≤ integers I q := by
    rw [image_eq];exact in_group d
  have lo := joint (image q A) (image q B) (integers I q) (clean q D A B)
    (descend q d) (nilpotent d nil) st (covers a b g sum pos small)
    (clean_le _ _ _) (on_clean d A B)
  rw [image_eq] at lo
  rw [pow_add]
  exact (Nat.mul_le_mul_left _ (volume d dual q)).trans
    (lo.trans (Nat.mul_le_mul a.2.2 b.2.2))

def shared (q : ℕ) (u : Book E) :=
  clean q (DefectBill.change u.run) (paid u.first) (paid u.second)

theorem exact_alignment (q : ℕ) (u : Book E) :
    shared q u=((ker (send q (u.first.G+u.first.L))) ⊓
      (ker (send q (u.second.G+u.second.L)))).map (reduce (Slot E) q) := by
  unfold shared clean
  rw [← DefectBill.first_eq,relation]
  have eq : DefectBill.change u.run-paid u.second=u.second.G+u.second.L := relation u.second
  rw [eq]

theorem actual (u : Book E) (eq : DefectBill.change u.run * DefectBill.change u.run=0)
    (d : Clear 0 (DefectBill.change u.run)) (dual : Dual (DefectBill.change u.run) K)
    (hq : E+1≤q) (ok : Accurate u q) :
    Nat.card (shared q u)*2^(q*Fintype.card K) ≤ 2^(u.total q) := by
  let G := u.first.G+u.second.G
  let L := u.first.L+u.second.L
  have sum : 1=paid u.first + paid u.second + G + L := by
    have a := u.first.identity
    have b := u.second.identity
    refine (diagonal u.run).symm.trans ((congrArg₂ (·+·) a b).trans ?_)
    unfold G L paid
    abel
  have w := Window.uniform L (by positivity : (0:ℝ) < 1/2^q) (Window.size E hq) ok.2
  exact charge_card d eq dual (pay u.first q) (pay u.second q) ok.1 sum w.1 w.2

end
end VerifierLift.Residue
