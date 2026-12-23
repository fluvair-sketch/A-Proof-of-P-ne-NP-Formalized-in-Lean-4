import VLResiduePort

/-! Use the actual identity and actual unipotent data slice, not just
their ranks. At every intermediate retention level one integer row
deletion per unit of allowed loss attains the optimal price. -/
namespace VerifierLift.Residue
noncomputable section
open scoped Classical
open PNP Replay
open VerifierLift.Lattice (Big Small Cube used table)
variable {n k E b q : ℕ} {D : Type} [Fintype D]

def run (e : Slot E ≃ Port D (Big n k)) (V : Cube n → Prop) (A : Finset (Small n k)) :
    Run E where
  replay := ⟨1,fun _ => 1⟩
  fast := ⟨1,fun _ => 1+pack e (table V A)⟩

theorem real_slices [DecidableEq D] (e : Slot E ≃ Port D (Big n k))
    (V : Cube n → Prop) (A : Finset (Small n k)) :
    (run e V A).F=(Pencil.encode D (table V A) Pencil.a).submatrix e e ∧
    (run e V A).Zhat=(Pencil.encode D (table V A) Pencil.c).submatrix e e ∧
    DefectBill.change (run e V A)=pack e (table V A) := by
  have r : (run e V A).F=1 := by
    change (∑ _ : Fin 1,(1 : Square E))=1
    rw [Fin.sum_univ_one]
  have f : (run e V A).Zhat=1+pack e (table V A) := by
    change (∑ _ : Fin 1,(1+pack e (table V A)))=_
    rw [Fin.sum_univ_one]
  have id' : (1 : VerifierLift.Orbit.Sq (Port D (Big n k))).submatrix e e=1 := by
    ext i j
    simp [Matrix.one_apply,e.injective.eq_iff]
  have m := Pencil.marks (D:=D) (table V A)
  rw [DefectBill.change,r,f,add_sub_cancel_left,m.1]
  have c : Pencil.encode D (table V A) Pencil.c=1+Pencil.twist D (table V A) := rfl
  rw [c, id']
  refine ⟨rfl,?_,rfl⟩
  ext i j
  simp [pack,Matrix.one_apply,e.injective.eq_iff]

theorem remove (V : Cube n → Prop) (A T : Finset (Small n k)) (le : T⊆A) :
    table V A - table V T=table V (A \ T) := by
  ext i j
  by_cases p : ∃ t : Small n k, Lattice.place t=i
  · obtain ⟨t,rfl⟩ := p
    rw [Matrix.sub_apply,Lattice.at_row,Lattice.at_row,Lattice.at_row]
    by_cases h : t∈T
    · simp [h,le h]
    · simp [h]
  · have z (S : Finset (Small n k)) : table V S i j=0 := by
      have no : ¬∃ t∈S, Lattice.place t=i ∧ Lattice.hit V t j := by
        rintro ⟨t,_,eq,_⟩
        exact p ⟨_,eq⟩
      simp [table,no]
    rw [Matrix.sub_apply,z,z,z,sub_zero]

theorem trimmed (V : Cube n → Prop) (A : Finset (Small n k)) (b : ℕ) :
    ∃ T ⊆ A, (table V T).rank=used V A-b ∧ (table V A-table V T).rank≤b := by
  obtain ⟨T,sub,sz⟩ := Finset.exists_subset_card_eq (s:=A) (n:=A.card-b) (Nat.sub_le _ _)
  have r := (Lattice.exact_box (D:=Unit) V T).1
  refine ⟨T,sub,?_,?_⟩
  · rw [r,used,used,sz];split <;> simp
  · rw [remove _ _ _ sub]
    refine (Lattice.outer V _).trans ?_
    rw [Finset.card_sdiff_of_subset sub,sz]
    omega

variable [DecidableEq D]

theorem floor (e : Slot E ≃ Port D (Big n k)) (V : Cube n → Prop) (A : Finset (Small n k))
    (v : Book E) (same : v.run=run e V A) (hq : E+1≤q)
    (a : Accurate v q) (l : Retains v q b) :
    q*(2^E+(used V A-b)) ≤ v.total q := by
  have eq : DefectBill.change v.run=pack e (table V A) :=
    (congrArg DefectBill.change same).trans (real_slices e V A).2.2
  unfold used
  by_cases yes : ∃ w, V w
  · rw [ite_eq_left yes,← Fintype.card_coe]
    obtain ⟨w,ok⟩ := yes
    have dual : Dual (DefectBill.change v.run) (↥A) := by
      rw [eq];exact extract_pack _ (Lattice.table_dual _ ok)
    exact lower v (by rw [eq];exact (square _ _).1)
      (by rw [eq];exact clear_pack _ (Lattice.thin V A)) dual hq a l
  · rw [ite_eq_right yes,Nat.zero_sub,add_zero]
    exact Window.total v hq a

theorem frontier (e : Slot E ≃ Port D (Big n k)) (V : Cube n → Prop)
    (A : Finset (Small n k)) (b : ℕ) :
    ∃ u : Book E, u.run=run e V A ∧ u.first.L=0 ∧ u.second.L=0 ∧ u.first.G= -u.second.G ∧
      u.second.G.rank≤b ∧ ∀ q, Accurate u q ∧ Retains u q b ∧
        u.first.price q=q*2^E ∧ u.second.price q=q*(used V A-b) ∧
        u.total q=q*(2^E+(used V A-b)) ∧
        (E+1≤q → ∀ v : Book E, v.run=run e V A → Accurate v q →
          Retains v q b → u.total q ≤ v.total q) := by
  obtain ⟨T,_,rank,cap⟩ := trimmed V A b
  have eq := (real_slices e V A).2.2
  let X := pack e (table V T)
  have limit : (DefectBill.change (run e V A)-X).rank ≤ b := by
    unfold X
    rw [eq,pack_sub,(square _ _).2]
    exact cap
  have price : X.rank=used V A-b := (square _ _).2.trans rank
  have x : Clear 0 X := clear_pack e (Lattice.thin V T)
  have d : Clear 0 (DefectBill.change (run e V A)) := by
    rw [eq];exact clear_pack _ (Lattice.thin V A)
  obtain ⟨u,h,l,r,g,s,c⟩ := attainable _ _ (square e _).1 x d limit
  refine ⟨u,h,l,r,by rw [g,s],by rwa [s],fun q => ?_⟩
  obtain ⟨a,t,left,right,full⟩ := c q
  rw [price] at right full
  exact ⟨a,t,left,right,full,fun hq v same ok good =>
    full.trans_le (floor _ _ _ v same hq ok good)⟩

end
end VerifierLift.Residue
