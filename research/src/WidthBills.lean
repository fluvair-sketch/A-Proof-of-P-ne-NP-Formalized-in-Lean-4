import KoszulPrice

/-! Real upper bounds with named factors and an exact common replacement. -/
namespace VerifierLift
noncomputable section
variable {I W U : Type} {T P Q : Tensor I W} {m n : ℕ}

theorem width_indexed [Fintype U] (x y : U → I → ℝ) (z : U → W → ℝ) :
    Width (∑ i, pureT (x i) (y i) (z i)) (Fintype.card U) := by
  let e := Fintype.equivFin U
  exact ⟨x ∘ e.symm,y ∘ e.symm,z ∘ e.symm, (Equiv.sum_comp e.symm
    (fun i => pureT (x i) (y i) (z i))).symm⟩

theorem Width.add (p : Width P m) (s : Width Q n) : Width (P+Q) (m+n) := by
  obtain ⟨x,y,z,rfl⟩ := p
  obtain ⟨x',y',z',rfl⟩ := s
  have h := width_indexed (Sum.elim x x') (Sum.elim y y') (Sum.elim z z')
  rw [Fintype.sum_sum_type,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin] at h
  exact h

theorem width_zero : Width (0 : Tensor I W) 0 := by
  exact ⟨fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,by simp⟩

theorem width_one (x y : I → ℝ) (z : W → ℝ) : Width (pureT x y z) 1 := by
  exact ⟨fun _ => x,fun _ => y,fun _ => z,by simp⟩

def direct (h : Width T n) (g : OnGrid 1 1 T) : Bill T where
  count := 1
  parts := fun _ => ⟨T,n,0,h,by simpa using g⟩
  G := 0
  L := 0
  eq := by simp

theorem exact_pair (eq : T = P+Q) (p : Width P m) (s : Width Q n)
    (gp : OnGrid 1 1 P) (gs : OnGrid 1 1 Q) :
    ∃ u : Joint T, u.F = 0 ∧ u.Z = Q ∧
      ∀ q, u.precise q ∧ u.first.price q = q*m ∧ u.second.price q = q*n ∧
        u.cost q = q*(m+n) := by
  have left : T + 0 - Q = P := by rw [eq,add_zero,add_sub_cancel_right]
  have right : Q - (0 : Tensor I W) = Q := sub_zero _
  let u : Joint T := ⟨0,Q,
    direct (show Width (T + 0 - Q) m from left.symm ▸ p)
      (show OnGrid 1 1 (T + 0 - Q) from left.symm ▸ gp),
    direct (show Width (Q - 0) n from right.symm ▸ s)
      (show OnGrid 1 1 (Q - 0) from right.symm ▸ gs)⟩
  refine ⟨u,rfl,rfl,fun q => ?_⟩
  have a : u.first.price q = q*m := by
    change (∑ _ : Fin 1, (q+0)*m) = _
    rw [Fin.sum_univ_one,add_zero]
  have b : u.second.price q = q*n := by
    change (∑ _ : Fin 1, (q+0)*n) = _
    rw [Fin.sum_univ_one,add_zero]
  refine ⟨?_,a,b,by rw [Joint.cost,a,b,Nat.mul_add]⟩
  constructor
  · intro w i j
    change Grid _ _ (((0:Tensor I W)+0) w i j)
    simpa using grid_zero 1 (2^q)
  · intro w i j
    change |((0:Tensor I W)+0) w i j| ≤ 1 / (2:ℝ)^q
    simp only [add_zero,Pi.zero_apply,Matrix.zero_apply,abs_zero]
    positivity

def Pay (T : Tensor I W) (q k : ℕ) : Prop := ∃ u : Joint T, u.precise q ∧ u.cost q = k

end
end VerifierLift
