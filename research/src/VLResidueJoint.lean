import VLResiduePeak

/-! Use the unchanged Joint, including the original source-specific
kernel, histories, rectangular pieces and four separate error slots.
There is no assumed existence of a Supply in the Book statements. -/
namespace VerifierLift.Residue
noncomputable section
open scoped Classical
open PNP Replay BarrierRoundTrip
open VerifierLift.Lattice (Big Small Cube table used)
variable {n k E q s : ℕ} {D : Type} [Fintype D] [DecidableEq D]

theorem full (u : Book E) (q : ℕ) :
    Retains u q 0 ↔ shared q u=integers (Slot E) q := by
  have incl : shared q u ≤ integers (Slot E) q := clean_le _ _ _
  let _ := finite_integers (Slot E) q
  let _ : Finite (shared q u) := finite_of incl
  have sz : Nat.card (integers (Slot E) q)=2^(q*2^E) := by rw [size,Fintype.card_fin]
  rw [Retains,Nat.sub_zero,← sz]
  constructor
  · intro le
    have onto := ((Nat.bijective_iff_injective_and_card (Submodule.inclusion incl)).mpr
      ⟨Submodule.inclusion_injective incl,le_antisymm (mono incl) le⟩).2
    apply le_antisymm incl
    intro z hz
    obtain ⟨v,eq⟩ := onto ⟨z,hz⟩
    have e : v.val=z := congrArg Subtype.val eq
    rw [← e];exact v.property
  · intro e;rw [e]

theorem estimates (e : Slot E ≃ Port D (Big n k)) (V : Cube n → Prop)
    (A : Finset (Small n k)) (hq : E+1≤q) :
    both (run e V A) q (used V A) ∧
    ∀ b, IsLeast {p | ∃ v : Book E, v.run=run e V A ∧ Accurate v q ∧
      Retains v q b ∧ v.total q=p} (q*(2^E+(used V A-b))) := by
  have bound : ∀ v : Book E, v.run=run e V A → Accurate v q → v.total q=q*2^E →
      Nat.card (shared q v) ≤ 2^(q*(2^E-used V A)) := by
    intro v same ok total
    by_cases on' : ∃ w, V w
    · rw [used,ite_eq_left on',← Fintype.card_coe]
      obtain ⟨w,h⟩ := on'
      have eq := (real_slices e V A).2.2
      exact ceiling _ v same (by rw [eq];exact clear_pack _ (Lattice.thin V A))
        (by rw [eq];exact (square _ _).1)
        (by rw [eq];exact extract_pack _ (Lattice.table_dual _ h)) hq ok total
    · let _ := finite_integers (Slot E) q
      have lo := mono (show shared q v ≤ integers (Slot E) q from clean_le _ _ _)
      rw [used,ite_eq_right on',Nat.sub_zero]
      rwa [size,Fintype.card_fin] at lo
  constructor
  · obtain ⟨u,eq,_,_,_,_,c⟩ := frontier e V A (used V A)
    obtain ⟨acc,lo,_,_,price,_⟩ := c q
    rw [Nat.sub_self,add_zero] at price
    have max' := le_antisymm (bound u eq acc price) lo
    exact ⟨⟨u,eq,acc,price,max'⟩,by rintro _ ⟨v,h,a,p,rfl⟩;exact bound _ h a p⟩
  intro b
  obtain ⟨u,eq,_,_,_,_,c⟩ := frontier e V A b
  obtain ⟨ok,l,_,_,p,_⟩ := c q
  exact ⟨⟨u,eq,ok,l,p⟩,by rintro _ ⟨v,h,a,t,rfl⟩;exact floor _ _ _ _ h hq a t⟩

def costs (parent : Weaving.Supply) (r : Run (3*s)) (q b : ℕ) :=
  {p | ∃ u : ArithmeticTransfer.Joint parent s, u.run=r ∧ u.precise q ∧
    Retains u.toBook q b ∧ u.charge q=p}

theorem original (parent : Weaving.Supply) (e : Slot (3*s) ≃ Port D (Big n k))
    (V : Cube n → Prop) (A : Finset (Small n k)) (hq : 3*s+1 ≤ q) :
    IsGreatest {z | ∃ u : ArithmeticTransfer.Joint parent s, u.run=run e V A ∧
      u.precise q ∧ u.charge q=q*2^(3*s) ∧ Nat.card (shared q u.toBook)=z}
      (2^(q*(2^(3*s)-used V A))) ∧
    ∀ b, IsLeast (costs parent (run e V A) q b) (q*(2^(3*s)+(used V A-b))) := by
  obtain ⟨⟨⟨a,same,ok,paid',hits⟩,best⟩,all⟩ := estimates e V A hq
  constructor
  · refine ⟨⟨LapPrice.joint parent a,same,ok,paid',hits⟩,?_⟩
    rintro z ⟨u,h,p,c,eq⟩
    exact best ⟨u.toBook,h,p,c,eq⟩
  intro b
  obtain ⟨⟨v,h,pass,t,price⟩,low⟩ := all b
  refine ⟨⟨LapPrice.joint parent v,h,pass,t,price⟩,?_⟩
  rintro cost ⟨u,same',acc,le,e⟩
  exact low ⟨u.toBook,same',acc,le,e⟩

end
end VerifierLift.Residue
