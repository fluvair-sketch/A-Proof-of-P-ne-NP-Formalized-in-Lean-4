import VLResidueBit

/-! A one-unit strict drop from the cost q(N+r) already forces
a whole q-bit loss. This is a drop from the no-loss price, never
from the original qN threshold. The first step is attainable. -/
namespace VerifierLift.Residue
noncomputable section
open scoped Classical
open PNP Replay LinearMap
open VerifierLift.Lattice (Cube Small Big used)
variable {K : Type} [Fintype K] [DecidableEq K] {q E n k : ℕ}

theorem part {T : Square E} (v : Replay.Bill (E:=E) T) (q : ℕ) :
    q*(paid v).rank ≤ v.price q := by
  have h := Nat.mul_le_mul_left q (Determinant.rank_sum_le
    (fun i => (v.parts i).matrix) Finset.univ)
  rw [Finset.mul_sum] at h
  exact h.trans (Finset.sum_le_sum (fun i _ =>
    Nat.mul_le_mul (Nat.le_add_right _ _) (v.parts i).rank_cap))

theorem even_bill {T : Square E} (v : Replay.Bill (E:=E) T) (q : ℕ)
    (h : Clear 0 T) (dual : Dual T K) (ev : Determinant.Divisible 1 (v.G+v.L)) :
    q*Fintype.card K ≤ v.price q := by
  obtain ⟨clear,kill⟩ := big ev
  have eq : paid v = T-(v.G+v.L) := by rw [← relation,sub_sub_cancel]
  have c : Clear 0 (paid v) := by rw [eq];exact h.minus clear
  have im : image 1 (paid v)=image 1 T := by
    rw [eq,image,sub_send,kill,sub_zero];rfl
  have upper := (bound c 1).2
  rw [im,add_zero,one_mul] at upper
  have lo := (volume h dual 1).trans upper
  rw [one_mul] at lo
  have le : Fintype.card K ≤ (paid v).rank :=
    le_of_not_gt fun gt => not_lt_of_ge lo (Nat.pow_lt_pow_right (by decide) gt)
  exact (Nat.mul_le_mul_left _ le).trans (part v q)

theorem unit_clear : Clear 0 (1 : Square E) := by
  apply integral
  intro i j;rw [Matrix.one_apply];split
  · exact ⟨1,by simp⟩
  · exact ⟨0,by simp⟩

theorem complement {D : Square E} (d : Clear 0 D) (nil : D*D=0) :
    Dual (1-D) (Slot E) := by
  have c : Clear 0 (1+D) := by
    rw [← sub_neg_eq_add];exact unit_clear.minus d.neg
  refine ⟨1,1+D,unit_clear,c,?_⟩
  rw [Matrix.one_mul,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_add,Matrix.mul_one,nil,
    add_zero,add_sub_cancel_right]

theorem first_drop (u : Book E) (d : Clear 0 (DefectBill.change u.run))
    (nil : DefectBill.change u.run*DefectBill.change u.run=0)
    (dual : Dual (DefectBill.change u.run) K) (small : u.total q < q*(2^E+Fintype.card K)) :
    Nat.card (shared q u) ≤ 2^(q*(2^E-1)) := by
  by_contra! large
  have h : 2^(q*(Fintype.card (Slot E)-1)) < Nat.card (shared q u) := by
    rwa [Fintype.card_fin]
  have base : Clear 0 (u.run.Z-u.run.Zhat) := by
    rw [DefectBill.first_eq];exact unit_clear.minus d
  have test : Dual (u.run.Z-u.run.Zhat) (Slot E) := by
    rw [DefectBill.first_eq];exact complement d nil
  obtain ⟨p,a⟩ := (pay u.first q).1
  obtain ⟨l,c⟩ := (pay u.second q).1
  have f : Clear (p+0) (u.first.G+u.first.L) := by rw [← relation];exact base.minus a
  have s : Clear (l+0) (u.second.G+u.second.L) := by rw [← relation];exact d.minus c
  have e := common_even f (shared q u)
    (by rw [exact_alignment];exact Submodule.map_mono inf_le_left) h
  have g := common_even s (shared q u)
    (by rw [exact_alignment];exact Submodule.map_mono inf_le_right) h
  have low := Nat.add_le_add (even_bill u.first q base test e)
    (even_bill u.second q d dual g)
  rw [← Nat.mul_add,Fintype.card_fin] at low
  exact not_lt_of_ge low small

variable {D : Type} [Fintype D] [DecidableEq D]

theorem sharp_step (e : Slot E ≃ Port D (Big n k)) (V : Cube n → Prop)
    (A : Finset (Small n k)) (pos : 0<used V A) (hq : 0<q) :
    IsGreatest {z | ∃ u : Book E, u.run=run e V A ∧ Accurate u q ∧
      u.total q<q*(2^E+used V A) ∧ Nat.card (shared q u)=z} (2^(q*(2^E-1))) := by
  have use' : ∃ w, V w := by
    by_contra no
    simp [used,no] at pos
  obtain ⟨w,ok⟩ := use'
  have upper (v : Book E) (same : v.run=run e V A)
      (low : v.total q<q*(2^E+used V A)) : Nat.card (shared q v) ≤ 2^(q*(2^E-1)) := by
    have eq : DefectBill.change v.run=pack e (Lattice.table V A) :=
      (congrArg DefectBill.change same).trans (real_slices e V A).2.2
    have h : Dual (DefectBill.change v.run) (↥A) := by
      rw [eq];exact extract_pack _ (Lattice.table_dual _ ok)
    rw [used,ite_eq_left (show ∃ u, V u from ⟨w,ok⟩),← Fintype.card_coe] at low
    exact first_drop v (by rw [eq];exact clear_pack _ (Lattice.thin V A))
      (by rw [eq];exact (square _ _).1) h low
  obtain ⟨u,same,_,_,_,_,fees⟩ := frontier e V A 1
  obtain ⟨a,good,_,_,p,_⟩ := fees q
  have low : u.total q<q*(2^E+used V A) := by
    rw [p]
    exact Nat.mul_lt_mul_of_pos_left (by omega) hq
  exact ⟨⟨u,same,a,low,le_antisymm (upper u same low) good⟩,
    by rintro _ ⟨v,eq,_,l,rfl⟩;exact upper v eq l⟩

end
end VerifierLift.Residue
