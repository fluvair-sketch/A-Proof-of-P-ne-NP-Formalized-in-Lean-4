import VLResidueFrontier

/-! At the unrestricted optimum a single coefficientwise recipe
achieves the largest possible simultaneous error-free residue domain:
pay only I, and use the opposed errors -D,D. The count is a global
invariant and does not have to be computed by the recipe. -/
namespace VerifierLift.Residue
noncomputable section
open scoped Classical
open PNP Replay
open VerifierLift.Orbit (Sq Slender Thin)
variable {E q : ℕ} {K I D : Type} [Fintype K] [DecidableEq K]
  [Fintype I] [DecidableEq I] [Fintype D]

def both (r : Run E) (q rnk : ℕ) :=
  IsGreatest {s | ∃ u : Book E, u.run=r ∧ Accurate u q ∧ u.total q=q*2^E ∧
    Nat.card (shared q u)=s} (2^(q*(2^E-rnk)))

theorem ceiling (r : Run E) (v : Book E) (same : v.run=r)
    (d : Clear 0 (DefectBill.change r))
    (nil : DefectBill.change r*DefectBill.change r=0)
    (dual : Dual (DefectBill.change r) K)
    (hq : E+1≤q) (ok : Accurate v q) (eq : v.total q=q*2^E) :
    Nat.card (shared q v) ≤ 2^(q*(2^E-Fintype.card K)) := by
  subst r
  exact necessary v nil d dual hq ok eq

theorem witness (r : Run E) (d : Clear 0 (DefectBill.change r))
    (nil : DefectBill.change r*DefectBill.change r=0)
    (dual : Dual (DefectBill.change r) K)
    (cap : (DefectBill.change r).rank ≤ Fintype.card K) :
    ∃ u : Book E, u.run=r ∧ u.first.L=0 ∧ u.second.L=0 ∧
      u.first.G= -DefectBill.change r ∧ u.second.G=DefectBill.change r ∧
      ∀ q, Accurate u q ∧ u.first.price q=q*2^E ∧ u.second.price q=0 ∧
        u.total q=q*2^E ∧ (E+1≤q →
          Nat.card (shared q u)=2^(q*(2^E-Fintype.card K)) ∧
          both r q (Fintype.card K)) := by
  obtain ⟨u,same,l,m,g,h,c⟩ := attainable r 0 (by simp) (fun i j => ⟨0,by simp⟩)
    d (b:=Fintype.card K) (by rwa [sub_zero])
  rw [sub_zero] at g h
  refine ⟨u,same,l,m,g,h,fun j => ?_⟩
  obtain ⟨ok,lo,a,b,e⟩ := c j
  rw [Matrix.rank_zero,mul_zero] at b
  rw [Matrix.rank_zero,add_zero] at e
  refine ⟨ok,a,b,e,fun hq => ?_⟩
  have eq := le_antisymm (ceiling r u same d nil dual hq ok e) lo
  exact ⟨eq,⟨⟨u,same,ok,e,eq⟩,by
    rintro _ ⟨v,sv,lv,ev,rfl⟩
    exact ceiling r v sv d nil dual hq lv ev⟩⟩

theorem packed (r : Run E) (e : Slot E ≃ Port D I) (R : Sq I)
    (rep : DefectBill.change r=pack e R)
    (tiny : ∀ i j, Thin (R i j)) {H : ℕ} (dual : Lattice.Dual R K H)
    (rank : R.rank=Fintype.card K) :
    ∃ u : Book E, u.run=r ∧ u.first.L=0 ∧ u.second.L=0 ∧
      u.first.G= -DefectBill.change r ∧ u.second.G=DefectBill.change r ∧
      ∀ q, Accurate u q ∧ u.first.price q=q*2^E ∧ u.second.price q=0 ∧
        u.total q=q*2^E ∧ (E+1≤q →
          Nat.card (shared q u)=2^(q*(2^E-R.rank)) ∧ both r q R.rank) := by
  rw [rank]
  apply witness (K:=K)
  · rw [rep];exact clear_pack _ tiny
  · rw [rep];exact (square _ _).1
  · rw [rep];exact extract_pack _ dual
  · rw [rep,(square _ _).2,rank]

theorem thin_peak (r : Run E) (e : Slot E ≃ Port D I) (R : Sq I)
    (rep : DefectBill.change r=pack e R)
    (tiny : ∀ i j, Thin (R i j)) (dual : Slender R) (hq : E+1 ≤ q) :
    both r q R.rank := by
  obtain ⟨idx,V,h,sm⟩ := dual
  have d : Lattice.Dual R (Fin R.rank) 1 :=
    ⟨idx,V,h,fun i j => Lattice.coeff_of_thin (sm i j)⟩
  obtain ⟨u,_,_,_,_,_,c⟩ := packed r e R rep tiny d (Fintype.card_fin _).symm
  exact ((c q).2.2.2.2 hq).2

end
end VerifierLift.Residue
