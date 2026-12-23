import VLLoopGap
import VLGenerator

/-!
Four independent ports for one fixed source: row address, two
matrix legs, named candidate. Inactive and ill-formed labels are
allowed and make no contribution to the difference.
-/
namespace VerifierLift.Loop
noncomputable section
open scoped Classical
open Source (Word)
open Zeta (left right)
open Batch (Charged Four)
abbrev Panel := Tensor Carrier (Word × Choice Word)
abbrev Positive (x : Word) := ↥(real x)
def count (x : Word) := (real x).card
def simpleT (x : Word) : Panel := fun p => tensor (Prow x p.1) p.2
def hardT (x : Word) : Panel := fun p => tensor (H x p.1) p.2
def changeT (x : Word) := simpleT x - hardT x
def fixedPanel : Panel := fun p => tensor (fun _ : Word => False) p.2

variable {x a b w : Word} {q : ℕ}

theorem fwd (x : Word) :
    hardT x = pull (Batch.change (perm x)) (simpleT x) := by
  funext z
  exact congrFun (congrArg tensor (row _ _)) z.2
theorem back (x : Word) :
    simpleT x = pull (Batch.change (perm x).symm) (hardT x) := by
  funext z
  exact congrFun (congrArg tensor (inverse_row _ _)) z.2

theorem identical (x : Word) :
    (∀ k, Four (hardT x) k ↔ Four (simpleT x) k) ∧
    (∀ q a b, Charged (hardT x) q a b ↔ Charged (simpleT x) q a b) := by
  exact ⟨fun _ => ⟨fun h => (back x).symm ▸ h.read (perm x).symm,
      fun h => (fwd x).symm ▸ h.read (perm x)⟩,
    fun _ _ _ => ⟨fun h => (back x).symm ▸ h.read (perm x).symm,
      fun h => (fwd x).symm ▸ h.read (perm x)⟩⟩

def indicator (g : Prop) : ℝ := if g then 1 else 0

theorem delta (x a w : Word) :
    indicator (Prow x a w) - indicator (H x a w) =
    if live x w then (if a=w then 1 else 0) - (if a=root x then 1 else 0) else 0 := by
  by_cases win : live x w
  · by_cases eq : a = root x
    · subst a
      have no : ¬Prow x (root x) w := P_base
      have yes := H_base.mpr win
      simp [indicator,win,no,yes,Ne.symm win.2]
    · by_cases same : a=w
      · subst a
        have yes := explicit win
        simp [indicator,win,yes,H,eq]
      · have equiv : Prow x a w ↔ H x a w := by
          rw [Prow,H,or_iff_right eq]
          exact and_congr_right fun _ => and_congr_right fun _ =>
            ⟨fun le => lt_of_le_of_ne le (Ne.symm same),fun lt => lt.le⟩
        by_cases openA : H x a w
        · simp [indicator,openA,equiv.mpr openA,same,eq]
        · simp [indicator,openA,mt equiv.mp openA,same,eq]
  · simp [indicator,Prow,H,win]

def coord (w : Word) : Choice Word → ℝ
  | .inl _ => 0
  | .inr t => if t=w then 1 else 0
def layer (x : Word) (g : Word → Word → ℝ) : Panel :=
  ∑ a : Positive x, pureT left right (fun z => g z.1 a.val * coord a.val z.2)
def known (x : Word) (a w : Word) := indicator (Prow x a w)
def correction (x : Word) (a w : Word) : ℝ :=
  (if a=w then 1 else 0) - (if a=root x then 1 else 0)

theorem layer_width (x : Word) (g : Word → Word → ℝ) : Four (layer x g) (count x) := by
  have z := Zeta.four_sum (fun a : Positive x => fun b => g b a.val)
    (fun _ => left) (fun _ => right) (fun a => coord a.val)
  rw [Fintype.card_coe] at z
  exact z

theorem layer_zero (x : Word) (g : Word → Word → ℝ) (a : Word) (t : Bool) :
    layer x g (a,.inl t) = 0 := by
  ext i j
  rw [layer,Finset.sum_apply,Matrix.sum_apply]
  simp [pureT,coord]

theorem entry (x : Word) (g : Word → Word → ℝ) (a w : Word) (i j : Carrier) :
    layer x g (a,.inr w) i j = left i * right j * (if live x w then g a w else 0) := by
  rw [layer,Finset.sum_apply,Matrix.sum_apply]
  by_cases ok : live x w
  · let t : Positive x := ⟨w,real_mem.mpr ok⟩
    rw [Finset.sum_eq_single_of_mem t (Finset.mem_univ _)]
    · simp [pureT,coord,ok,t]
    · intro u _ ne
      have miss : w ≠ u.val := fun eq => ne (Subtype.ext eq.symm)
      simp [pureT,coord,miss]
  · have miss (a : Positive x) : w ≠ a.val :=
      fun eq => ok (eq.symm ▸ real_mem.mp a.property)
    simp [pureT,coord,ok,miss]

theorem swing (V : Word → Prop) (w : Word) (i j : Carrier) :
    tensor V (.inr w) i j = (1 : Matrix Carrier Carrier ℝ) i j +
      left i * right j * indicator (V w) := by
  by_cases e : V w
  · simp [tensor,e,indicator,Zeta.direction,Matrix.vecMulVec_apply]
  · simp [tensor,e,indicator]

theorem full_eq (x : Word) : simpleT x = fixedPanel + layer x (known x) := by
  funext z
  rcases z with ⟨a,t|w⟩
  · rw [Pi.add_apply,layer_zero,add_zero]
    cases t <;> rfl
  · ext i j
    rw [Pi.add_apply,Matrix.add_apply,entry,simpleT,swing]
    by_cases e : live x w
    · simp [fixedPanel,tensor,known,e]
    · simp [fixedPanel,tensor,indicator,Prow,e]

theorem difference (x : Word) : changeT x = layer x (correction x) := by
  funext z
  rcases z with ⟨a,t|w⟩
  · rw [changeT,Pi.sub_apply,layer_zero]
    cases t <;> exact sub_self _
  · ext i j
    rw [changeT,Pi.sub_apply,Matrix.sub_apply,simpleT,hardT,swing,swing,entry,
      add_sub_add_left_eq_sub,← mul_sub,delta]
    rfl

theorem fixed_width : Four fixedPanel 19 := by
  let V := fun _ : Word => False
  have eq : optimum V = 19 := by simp [V,optimum,flag]
  have h : Width (tensor V) 19 := eq ▸ (exact_CP V).1
  obtain ⟨a,b,c,e⟩ := h
  refine ⟨fun _ _ => 1,a,b,c,?_⟩
  funext z
  change tensor V z.2 = _
  rw [e,Finset.sum_apply,Finset.sum_apply]
  simp only [pureT,one_mul]

theorem integral (V : Word → Prop) (z : Choice Word) (i j : Carrier) :
    Grid 1 1 (tensor V z i j) := by
  have h := Grid.add (base_grid V z i j) (extra_grid V z i j)
  rw [split_tensor,Pi.add_apply,Matrix.add_apply]
  exact h

theorem upper (x : Word) (q : ℕ) :
    Four (simpleT x) (19+count x) ∧ Four (changeT x) (count x) ∧
    Charged (simpleT x) q (q*19) (q*count x) ∧ Charged (changeT x) q 0 (q*count x) := by
  have f := layer_width x (known x)
  have k : Four (changeT x) (count x) := (difference x).symm ▸ layer_width _ _
  have main : OnGrid 1 1 (simpleT x) := fun z => integral _ _
  have h : OnGrid 1 1 fixedPanel := fun z => integral _ _
  have rest : OnGrid 1 1 (layer x (known x)) := by
    have e : layer x (known x) = simpleT x - fixedPanel := by rw [full_eq,add_sub_cancel_left]
    rw [e]
    exact fun z i j => (main z i j).sub (h z i j)
  have ch : OnGrid 1 1 (changeT x) :=
    fun z i j => (main z i j).sub (integral (H x z.1) z.2 i j)
  have blank : Four (0 : Panel) 0 :=
    ⟨fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,by simp⟩
  have bill := Zeta.actualPair (zero_add (changeT x)).symm blank k
    (fun _ _ _ => grid_zero _ _) ch q
  rw [mul_zero] at bill
  exact ⟨(full_eq x).symm ▸ Zeta.combine fixed_width f,k,
    Zeta.actualPair (full_eq x) fixed_width f h rest q,bill⟩

end
end VerifierLift.Loop
