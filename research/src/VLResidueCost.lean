import VLResidueBalance
import VLRetarget

/-!
Retaining at least 2^(q(N-b)) common residue classes costs at least
q(N+max(r-b,0)). A real rank-b perturbation on a common domain
suffices to ensure retention. This rank condition is only a sufficient
condition; the counting lower bound itself uses the actual classes.
-/
namespace VerifierLift.Residue
noncomputable section
open scoped Classical
open PNP Replay LinearMap
variable {E q b : ℕ} {K J : Type} [Fintype K] [DecidableEq K] [Fintype J]

def Retains (u : Book E) (q b : ℕ) := 2^(q*(2^E-b)) ≤ Nat.card (shared q u)

theorem lower (u : Book E) (nil : DefectBill.change u.run * DefectBill.change u.run=0)
    (d : Clear 0 (DefectBill.change u.run)) (dual : Dual (DefectBill.change u.run) K)
    (hq : E+1≤q) (ok : Accurate u q) (good : Retains u q b) :
    q*(2^E+(Fintype.card K-b)) ≤ u.total q := by
  have v := actual u nil d dual hq ok
  have h : 2^(q*(2^E-b)) * 2^(q*Fintype.card K) ≤ 2^(u.total q) :=
    (Nat.mul_le_mul_right _ good).trans v
  rw [← pow_add,← Nat.mul_add] at h
  have le : q*(2^E-b+Fintype.card K) ≤ u.total q :=
    le_of_not_gt (fun a => not_lt_of_ge h (Nat.pow_lt_pow_right (by decide) a))
  by_cases z : Fintype.card K ≤ b
  · rw [Nat.sub_eq_zero_of_le z,add_zero]
    exact Window.total u hq ok
  · exact (Nat.mul_le_mul_left _ (show 2^E+(Fintype.card K-b) ≤ 2^E-b+Fintype.card K by omega)).trans le

theorem necessary (u : Book E) (nil : DefectBill.change u.run * DefectBill.change u.run=0)
    (d : Clear 0 (DefectBill.change u.run)) (dual : Dual (DefectBill.change u.run) K)
    (hq : E+1≤q) (ok : Accurate u q) (full : u.total q=q*2^E) :
    Nat.card (shared q u) ≤ 2^(q*(2^E-Fintype.card K)) := by
  have h := actual u nil d dual hq ok
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0<(2:ℕ)^(q*Fintype.card K))
  rw [← pow_add,← Nat.mul_add]
  rw [full] at h
  exact h.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by omega)))

theorem from_kernel (u : Book E) {C : Matrix J (Slot E) ℝ} {h : ℕ} (c : Clear h C)
    (clear : ∀ z, act C z=0 →
      send q (u.first.G+u.first.L) z=0 ∧ send q (u.second.G+u.second.L) z=0)
    (cap : C.rank ≤ b) : Retains u q b := by
  have sub : (ker (act C)).map (reduce (Slot E) q) ≤ shared q u := by
    rw [exact_alignment]
    rintro _ ⟨z,mem,rfl⟩
    exact ⟨z,clear z mem,rfl⟩
  let _ := finite_integers (Slot E) q
  let _ : Finite (shared q u) := finite_of (clean_le _ _ _)
  have card := mono sub
  rw [saturated] at card
  have add := (ker (act C)).finrank_quotient_add_finrank
  rw [(act C).quotKerEquivRange.finrank_eq,Module.finrank_pi,Fintype.card_fin] at add
  have le := height_rank c
  exact le_trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by omega))) card

theorem cancelling (u : Book E) {C : Square E}
    (c : Clear 0 C) (a : u.first.G+u.first.L = -C) (d : u.second.G+u.second.L=C)
    (le : C.rank≤b) (q : ℕ) : Retains u q b := by
  apply from_kernel u c _ le
  intro z zero
  rw [a,d]
  have e : send q C z=0 := by rw [send,LinearMap.comp_apply,zero,map_zero]
  have t : send q (-C) z + send q C z=0 := by
    rw [← LinearMap.add_apply,← add_send,neg_add_cancel]
    change proj _ _ ((0 : Square E).mulVecLin (emb _ z))=0
    rw [Matrix.mulVecLin_zero,LinearMap.zero_apply,map_zero]
  rw [e,add_zero] at t
  exact ⟨t,e⟩

/-- A candidate paid difference X deletes only designated integer
directions. The actual histories remain those of r. -/
theorem attainable (r : Run E) (X : Square E) (nil : X*X=0)
    (x : Clear 0 X) (d : Clear 0 (DefectBill.change r))
    (cap : (DefectBill.change r-X).rank≤b) :
    ∃ u : Book E, u.run=r ∧ u.first.L=0 ∧ u.second.L=0 ∧
      u.first.G= -(DefectBill.change r-X) ∧ u.second.G=DefectBill.change r-X ∧
      ∀ q, Accurate u q ∧ Retains u q b ∧
        u.first.price q=q*2^E ∧ u.second.price q=q*X.rank ∧
        u.total q=q*(2^E+X.rank) := by
  have l : Determinant.Dyadic 0 (1-X) := DefectBill.unit_grid _ x
  let u : Book E := ⟨r,Retarget.shift (Books.pay l) _,Retarget.shift (Books.pay x) _⟩
  have first : u.first.G= -(DefectBill.change r-X) := by
    change (0:Square E)+((r.Z-r.Zhat)-(1-X))=_
    rw [DefectBill.first_eq];abel
  have second : u.second.G=DefectBill.change r-X := zero_add _
  have a : u.first.L=0 := rfl
  have c : u.second.L=0 := rfl
  have size : (1-X).rank=2^E := by
    have pair := DefectBill.overlap X
    rw [Matrix.mul_sub,Matrix.mul_one,nil,sub_zero,Fintype.card_fin] at pair
    omega
  refine ⟨u,rfl,a,c,first,second,fun q => ?_⟩
  have lq : u.first.price q = q*2^E := (Books.price l q).trans (congrArg (q*·) size)
  have rq : u.second.price q = q*X.rank := Books.price x q
  refine ⟨?_,cancelling u (d.minus x) (by rw [a,add_zero,first])
    (by rw [c,add_zero,second]) cap q,lq,rq,?_⟩
  · constructor
    · intro i j
      exact ⟨0,by rw [first,second,neg_add_cancel,Matrix.zero_apply,Int.cast_zero,mul_zero]⟩
    · intro i j;rw [a,c,add_zero,Matrix.zero_apply,abs_zero];positivity
  · rw [Book.total,lq,rq,Nat.mul_add]

end
end VerifierLift.Residue
