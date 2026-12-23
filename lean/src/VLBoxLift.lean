import VLBoundTest
import VLBoxTable

/-! Extract both copies of the rectangular row basis, then take the
diagonal three-slice test. This also works with a masked row subset. -/
namespace VerifierLift.Lattice
noncomputable section
open scoped Classical
open VerifierLift.Orbit (Sq Thin)
variable {I Y D : Type} [Fintype I] [Fintype Y] [Fintype D]
  [DecidableEq I] [DecidableEq Y] [DecidableEq D] {H : ℕ}

theorem from_minor {R : Sq I} {r c : Y → I} (inj : Function.Injective c)
    (h : ∃ V : Sq Y, R.submatrix r c*V=1 ∧ ∀ i j, Coeff H (V i j)) :
    Dual R Y H := by
  obtain ⟨V,eq,cap⟩ := h
  let P : Matrix I Y ℝ := Matrix.of fun i j => if i=c j then 1 else 0
  have pick : R.submatrix r id * P = R.submatrix r c := by
    ext i j
    simp [Matrix.mul_apply,P]
  refine ⟨r,P*V,?_,?_⟩
  · rwa [← Matrix.mul_assoc,pick]
  intro i j
  rw [Matrix.mul_apply]
  by_cases e : ∃ y, c y=i
  · obtain ⟨y,rfl⟩ := e
    rw [Finset.sum_eq_single_of_mem y (Finset.mem_univ _)]
    · simpa [P] using cap y j
    · intro z _ ne
      simp [P,inj.eq_iff,Ne.symm ne]
  · have no (y : Y) : i ≠ c y := fun eq => e ⟨y,eq.symm⟩
    simpa [P,no] using zero H

theorem rank_le {R : Sq I} (e : Dual R Y H) : Fintype.card Y ≤ R.rank := by
  obtain ⟨r,V,eq,_⟩ := e
  have lo := (Matrix.rank_mul_le_left _ V).trans (Matrix.rank_submatrix_le R r id)
  rwa [eq,Matrix.rank_one] at lo

theorem twice {R : Sq I} (h : Dual R Y H) : Dual (Pencil.bracket D R) (Y × Bool) H := by
  obtain ⟨r,V,eq,cap⟩ := h
  let f := fun i : Y × Bool => (Sum.inr (r i.1,i.2) : Port D I)
  let W : Matrix (Port D I) (Y × Bool) ℝ := Matrix.of fun k j =>
    match k with
    | .inl _ => 0
    | .inr (n,t) => if t=j.2 then 0 else -V n j.1
  have value (i j : Y) : (∑ k, R (r i) k * V k j) = if i=j then 1 else 0 := by
    have t : (R.submatrix r id * V) i j = (1 : Sq Y) i j := by rw [eq]
    rw [Matrix.mul_apply,Matrix.one_apply] at t
    exact t
  refine ⟨f,W,?_,?_⟩
  · ext ⟨i,s⟩ ⟨j,t⟩
    rw [Matrix.mul_apply,Fintype.sum_sum_type,Matrix.one_apply]
    cases s <;> cases t <;>
      simp [Fintype.sum_prod_type,W,f,Pencil.at_pair,value]
  · rintro (k|⟨k,t⟩) ⟨j,s⟩
    · exact zero _
    change Coeff H (if t=s then 0 else -V k j)
    split
    · exact zero H
    · exact (cap _ _).neg

abbrev Out (D I Y : Type) := (Port D I ⊕ Port D I) ⊕ (Y × Bool)

omit [DecidableEq I] [DecidableEq Y] [DecidableEq D] in
theorem size (le : Fintype.card Y ≤ Fintype.card I) :
    Fintype.card (Out D I Y) = 2*(Fintype.card (Port D I)+Fintype.card Y) ∧
    Fintype.card (Out D I Y) ≤ 3*Fintype.card (Port D I) := by
  simp only [Out,Port,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool]
  omega

theorem optimal {R : Sq I} (e : Dual R Y H) (cap : R.rank ≤ Fintype.card Y)
    (tiny : ∀ i j, Thin (R i j)) (hH : 1≤H) :
    R.rank=Fintype.card Y ∧
    IsLeast {m | Width (Pencil.encode D R) m} (Fintype.card (Port D I)+Fintype.card Y) ∧
    ∀ q, Safe (Fintype.card (Port D I)) H q →
      IsLeast {m | Pay (Pencil.encode D R) q m} (q*(Fintype.card (Port D I)+Fintype.card Y)) := by
  have rank := le_antisymm cap (rank_le e)
  obtain ⟨sz,limit⟩ := size (D:=D) ((rank_le e).trans (Matrix.rank_le_card_width _))
  obtain ⟨a,b,c⟩ := Pencil.marks (D:=D) R
  obtain ⟨p,id',scale,delta⟩ := detected a b c (Pencil.thin_pin D I) (Pencil.thin_twist tiny)
    (extend (twice (D:=D) e) hH)
  have up := Pencil.exhibit (D:=D) tiny
  rw [rank] at up
  obtain ⟨w,u,_,_,pay⟩ := up
  refine ⟨rank,⟨w,fun r hr => ?_⟩,fun q ok => ?_⟩
  · have l := p.cap hr
    rw [id',Matrix.rank_one,scale,sz] at l
    exact Nat.le_of_mul_le_mul_left l (by decide)
  · refine ⟨⟨u,(pay q).1,(pay q).2.2.2⟩,?_⟩
    rintro m ⟨v,f,rfl⟩
    have lo := costs p id' scale delta limit hH ok v f
    rw [sz,mul_left_comm] at lo
    exact Nat.le_of_mul_le_mul_left lo (by decide)

variable {n k : ℕ}

def used (V : Cube n → Prop) (A : Finset (Small n k)) := if ∃ w, V w then A.card else 0

theorem positive (n k : ℕ) : 1≤bound n k := Nat.one_le_pow _ _ (by omega)

theorem table_dual {V : Cube n → Prop} (A : Finset (Small n k)) {w : Cube n} (yes : V w) :
    Dual (table V A) (↥A) (bound n k) := by
  let c := fun i : ↥A => shift i.val w
  apply from_minor (r:=fun i : ↥A => place i.val) (c:=c)
  · exact fun _ _ e => Subtype.ext (shifted w e)
  · exact inverse A yes

theorem blank {J : Type} [Fintype J] {b : ℕ} :
    Dual (0 : Sq J) (Fin 0) b := by
  refine ⟨Fin.elim0,0,?_,fun _ i => Fin.elim0 i⟩
  ext i j
  exact Fin.elim0 i

theorem exact_box (V : Cube n → Prop) (A : Finset (Small n k)) :
    (table V A).rank=used V A ∧
    IsLeast {m | Width (Pencil.encode D (table V A)) m}
      (Fintype.card (Port D (Big n k))+used V A) ∧
    ∀ q, Safe (Fintype.card (Port D (Big n k))) (bound n k) q →
      IsLeast {m | Pay (Pencil.encode D (table V A)) q m}
        (q*(Fintype.card (Port D (Big n k))+used V A)) := by
  unfold used
  by_cases good : ∃ w, V w
  · rw [ite_eq_left good]
    obtain ⟨w,yes⟩ := good
    have t := optimal (D:=D) (table_dual A yes)
      (by rw [Fintype.card_coe];exact outer _ _) (thin V A) (positive n k)
    rwa [Fintype.card_coe] at t
  · rw [ite_eq_right good]
    have d : Dual (table V A) (Fin 0) (bound n k) := by rw [no_case good];exact blank
    have t := optimal (D:=D) d (by rw [no_case good,Matrix.rank_zero];exact Nat.zero_le _)
      (thin V A) (positive n k)
    rwa [Fintype.card_fin] at t

end
end VerifierLift.Lattice
