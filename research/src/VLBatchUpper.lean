import VLPolyTable

/-!
Separate the source word, two matrix ports, and the entire candidate
word. One rank-one swap difference for each admissible monomial and
19 terms for the constant panel. All entries of the resulting two
blocks are integral, including on malformed sources.
-/
namespace VerifierLift.Zeta
noncomputable section
open scoped Classical
open Complexity Complexity.SAT
open DefectTensor (Axis)
open Tables (Index)
open Batch (Four Charged Split)
variable {L : ℕ} {X I W J : Type} {T P Q : Tensor I (X × W)} {m n : ℕ}

theorem four_sum [Fintype J] (s : J → X → ℝ) (u v : J → I → ℝ) (w : J → W → ℝ) :
    Four (∑ i, pureT (u i) (v i) (fun z : X × W => s i z.1 * w i z.2)) (Fintype.card J) := by
  let e := Fintype.equivFin J
  refine ⟨s ∘ e.symm,u ∘ e.symm,v ∘ e.symm,w ∘ e.symm,?_⟩
  exact (Equiv.sum_comp e.symm (fun i =>
    pureT (u i) (v i) (fun z : X × W => s i z.1*w i z.2))).symm

theorem combine (a : Four P m) (b : Four Q n) : Four (P+Q) (m+n) := by
  obtain ⟨f,x,y,z,rfl⟩ := a
  obtain ⟨g,x',y',z',rfl⟩ := b
  have h := four_sum (Sum.elim f g) (Sum.elim x x') (Sum.elim y y') (Sum.elim z z')
  rw [Fintype.sum_sum_type,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin] at h
  exact h

theorem forget (h : Four T m) : Width T m := by
  obtain ⟨f,x,y,z,rfl⟩ := h
  exact ⟨x,y,fun i t => f i t.1*z i t.2,rfl⟩

abbrev BatchT (L : ℕ) := Tensor Carrier (Axis L × Choice (Index L))
def full (L : ℕ) : BatchT L := Batch.panel L ThreeSAT.Witness
def emptyPanel (L : ℕ) : BatchT L := fun p => tensor (fun _ : Index L => False) p.2
def left : Carrier → ℝ
  | .inl _ => 0
  | .inr (_,b) => if b then -1 else 1
def right (i : Carrier) : ℝ := -left i

def monPort (s : Key L) : Choice (Index L) → ℝ
  | .inl _ => 0
  | .inr w => mon s.val w

def deltaPanel (L : ℕ) : BatchT L := ∑ s : Key L,
  pureT left right (fun z => coef z.1 s.val * monPort s z.2)

theorem delta_four (L : ℕ) : Four (deltaPanel L) (faces L).card := by
  have h := four_sum (fun (s : Key L) (x : Axis L) => coef x s.val)
    (fun _ => left) (fun _ => right) monPort
  rw [Fintype.card_coe] at h
  exact h

theorem empty_four (L : ℕ) : Four (emptyPanel L) 19 := by
  let H := fun _ : Index L => False
  have h := (exact_CP H).1
  have eq : optimum H = 19 := by simp [optimum,flag,H]
  change Width (tensor H) (optimum H) at h
  rw [eq] at h
  obtain ⟨x,y,z,e⟩ := h
  refine ⟨fun _ _ => 1,x,y,z,?_⟩
  funext a
  change tensor H a.2 = _
  rw [e,Finset.sum_apply,Finset.sum_apply]
  simp only [pureT,one_mul]

theorem delta_entry (x : Axis L) (w : Index L) (i j : Carrier) :
    deltaPanel L (x,.inr w) i j = left i * right j * eval x w := by
  rw [deltaPanel,Finset.sum_apply,Matrix.sum_apply,expansion,Finset.mul_sum]
  rfl

theorem direction : swapM (Fin 17) Unit = 1 + Matrix.vecMulVec left right := by
  ext i j
  rcases i with d|⟨⟨⟩,a⟩ <;> rcases j with t|⟨⟨⟩,b⟩
  · simp [swapM,exchange,Matrix.one_apply,Matrix.vecMulVec_apply,left]
  · simp [swapM,exchange,Matrix.vecMulVec_apply,left]
  · simp [swapM,exchange,Matrix.vecMulVec_apply,right,left]
  · cases a <;> cases b <;>
      norm_num [swapM,exchange,Matrix.one_apply,Matrix.vecMulVec_apply,right,left]

theorem separated (L : ℕ) : full L = emptyPanel L + deltaPanel L := by
  funext z
  rcases z with ⟨x,w|w⟩
  · have hz : deltaPanel L (x,.inl w) = 0 := by
      ext i j
      rw [deltaPanel,Finset.sum_apply,Matrix.sum_apply]
      simp [pureT,monPort]
    rw [Pi.add_apply,hz,add_zero]
    cases w <;> rfl
  · ext i j
    rw [Pi.add_apply,Matrix.add_apply,delta_entry]
    by_cases ok : ThreeSAT.Witness (List.ofFn x) w.val
    · simp [full,Batch.panel,Range.atLength,emptyPanel,tensor,eval,ok,direction,Matrix.vecMulVec_apply]
    · simp [full,Batch.panel,Range.atLength,emptyPanel,tensor,eval,ok]

theorem integral (L : ℕ) : OnGrid 1 1 (full L) ∧ OnGrid 1 1 (emptyPanel L) := by
  have any {U : Type} (V : U → Prop) (w : Choice U) (i j : Carrier) :
      Grid 1 1 (tensor V w i j) := by
    have e := Grid.add (base_grid V w i j) (extra_grid V w i j)
    rw [split_tensor,Pi.add_apply,Matrix.add_apply]
    exact e
  exact ⟨fun _ _ _ => any _ _ _ _,fun _ _ _ => any _ _ _ _⟩

theorem actualPair (eq : T = P+Q) (p : Four P m) (s : Four Q n)
    (gp : OnGrid 1 1 P) (gs : OnGrid 1 1 Q) (q : ℕ) : Charged T q (q*m) (q*n) := by
  have left : T + 0 - Q = P := by rw [eq,add_zero,add_sub_cancel_right]
  have right : Q - (0 : Tensor I (X × W)) = Q := sub_zero _
  let u : Joint T := ⟨0,Q,
    direct (show Width (T + 0 - Q) m from left.symm ▸ forget p)
      (show OnGrid 1 1 (T + 0 - Q) from left.symm ▸ gp),
    direct (show Width (Q - 0) n from right.symm ▸ forget s)
      (show OnGrid 1 1 (Q - 0) from right.symm ▸ gs)⟩
  refine ⟨u,?_,?_,?_,fun _ => ?_,fun _ => ?_⟩
  · constructor
    · intro w i j
      change Grid _ _ (((0:Tensor I (X × W))+0) w i j)
      simpa using grid_zero 1 (2^q)
    · intro w i j
      change |((0:Tensor I (X × W))+0) w i j| ≤ 1 / (2:ℝ)^q
      simp only [add_zero,Pi.zero_apply,Matrix.zero_apply,abs_zero]
      positivity
  · change (∑ _ : Fin 1, (q+0)*m) = _
    rw [Fin.sum_univ_one,add_zero]
  · change (∑ _ : Fin 1, (q+0)*n) = _
    rw [Fin.sum_univ_one,add_zero]
  · change Four (T+0-Q) m
    rw [left];exact p
  · change Four (Q-0) n
    rw [right];exact s

theorem upper (L : ℕ) :
    Four (full L) (dimension L) ∧ ∀ q, Charged (full L) q (q*19) (q*(faces L).card) := by
  have eq : deltaPanel L = full L - emptyPanel L := by rw [separated,add_sub_cancel_left]
  have rest : OnGrid 1 1 (deltaPanel L) := by
    rw [eq]
    exact fun a i j => ((integral L).1 a i j).sub ((integral L).2 a i j)
  exact ⟨(separated L).symm ▸ combine (empty_four L) (delta_four L),
    actualPair (separated L) (empty_four L) (delta_four L) (integral L).2 rest⟩

end
end VerifierLift.Zeta
