import VLReflect

/-! Return to the literal one-pair 19/20 break. The same shear is
padded to an actual 64-slot Replay and checked at q=24. A strict
one-unit decrease below 1560 already requires losing all 24 bits
associated to one direction. The original 1536 floor never drops.
-/
namespace VerifierLift.PairThreshold
noncomputable section
open scoped Classical
open PNP Replay
open VerifierLift.Lattice (Big Small Cube table used)
open VerifierLift.Orbit (Sq Thin)

abbrev H := Big 0 1
abbrev Carrier' (d : ℕ) := Port (Fin d) H
def gate (p : Prop) : Cube 0 → Prop := fun _ => p
def A := (Finset.univ : Finset (Small 0 1))
def R (p : Prop) := table (gate p) A
def T (d : ℕ) (p : Prop) := Pencil.encode (Fin d) (R p)

theorem sizeH : Fintype.card H=1 := (Lattice.card_big 0 1).trans (pow_zero _)
theorem size (d : ℕ) : Fintype.card (Carrier' d)=d+2 := by
  simp only [Carrier',Port,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,
    sizeH,Fintype.card_bool,one_mul]

theorem amount (p : Prop) : used (gate p) A = if p then 1 else 0 := by
  have e : (∃ w, gate p w) ↔ p := ⟨fun ⟨_,h⟩ => h,fun h => ⟨fun _ => false,h⟩⟩
  simp only [used,e,A,Lattice.full_card,pow_zero]

theorem on : R True=1 := by
  ext i j
  have eq : i=j := funext fun u => Fin.elim0 u
  let s : Small 0 1 := fun u => Fin.elim0 u
  have h : ∃ v∈A, Lattice.place v=i ∧ Lattice.hit (gate True) v j :=
    ⟨s,Finset.mem_univ _,funext (fun u => Fin.elim0 u),funext (fun u => Fin.elim0 u),trivial⟩
  rw [R,table,Matrix.of_apply,ite_eq_left h,Matrix.one_apply,ite_eq_left eq]

theorem cp (d : ℕ) (p : Prop) :
    IsLeast {r | Width (T d p) r} (d+2+if p then 1 else 0) := by
  have h := (Lattice.exact_box (D:=Fin d) (gate p) A).2.1
  rw [amount] at h
  rw [← size d]
  exact h

theorem cost (d : ℕ) (le : d≤62) (p : Prop) :
    IsLeast {r | Pay (T d p) 24 r} (24*(d+2+if p then 1 else 0)) := by
  obtain ⟨rank,_,_⟩ := Lattice.exact_box (D:=Fin d) (gate p) A
  have t : (R p).rank=(if p then 1 else 0) := rank.trans (amount p)
  have sz : Fintype.card (Port (Fin d) H)=d+2 := size d
  constructor
  · obtain ⟨_,u,_,_,price⟩ := Pencil.exhibit (D:=Fin d) (R:=R p) (Lattice.thin _ _)
    have h := (price 24).2.2.2
    rw [show Fintype.card (Port (Fin d) (Big 0 1))=d+2 from sz,t] at h
    exact ⟨u,(price 24).1,h⟩
  rintro _ ⟨u,ok,rfl⟩
  by_cases yes : p
  · rw [ite_eq_left yes]
    have data : T d p=Pencil.encode (Fin d) (1 : Sq H) := by
      rw [T,propext (iff_true_intro yes),on]
    have read : (Reflect.test (Fin d) H).read (T d p) = 1 := by rw [data];exact Reflect.active _ _
    have card : Fintype.card (Rows (Fin d) H)=2*(d+2+1) := by rw [rows_size,sz,sizeH]
    have window : (Fintype.card (Rows (Fin d) H):ℝ)^2 * (9*(1/2^24)) ≤ 1/4 := by
      have small : (Fintype.card (Rows (Fin d) H):ℝ) ≤ 130 := by
        exact_mod_cast (show Fintype.card (Rows (Fin d) H)≤130 by omega)
      have w := pow_le_pow_left₀ (Nat.cast_nonneg _) small 2
      norm_num at w ⊢
      linarith only [w]
    have bound : 24*Fintype.card (Rows (Fin d) H) ≤ 2*u.cost 24 :=
      (Reflect.test (Fin d) H).lower read window u ok
    rw [card,mul_left_comm] at bound
    exact Nat.le_of_mul_le_mul_left bound (by decide)
  · rw [ite_eq_right yes,add_zero,← sz]
    have win : (Fintype.card (Port (Fin d) H):ℝ)^2 * (1*(1/2^24)) ≤ 1/4 := by
      have small : (Fintype.card (Port (Fin d) H):ℝ) ≤ 64 := by
        exact_mod_cast (show Fintype.card (Port (Fin d) H) ≤ 64 by omega)
      have v := pow_le_pow_left₀ (Nat.cast_nonneg _) small 2
      norm_num at v ⊢
      linarith only [v]
    have h : 24*Fintype.card (Port (Fin d) H) ≤ 1*u.cost 24 :=
      (VerifierLift.single Pencil.a).lower (Pencil.marks _).1 win u ok
    rwa [one_mul] at h

def order : Slot 6 ≃ Carrier' 62 :=
  Fintype.equivOfCardEq (by rw [size,Fintype.card_fin];decide)
def trial := Residue.run order (gate True) A

theorem one_unit :
    IsLeast {r | Width (T 17 False) r} 19 ∧ IsLeast {r | Width (T 17 True) r} 20 ∧
    IsLeast {p | Pay (T 17 False) 24 p} 456 ∧ IsLeast {p | Pay (T 17 True) 24 p} 480 ∧
    IsLeast {p | Pay (T 62 False) 24 p} 1536 ∧ IsLeast {p | Pay (T 62 True) 24 p} 1560 ∧
    IsGreatest {z | ∃ u : Book 6, u.run=trial ∧ Accurate u 24 ∧ u.total 24 < 1560 ∧
      Nat.card (Residue.shared 24 u)=z} (2^1512) ∧
    Accurate (Residue.fixed trial) 24 ∧ (Residue.fixed trial).total 24=1536 ∧
    Nat.card (Residue.shared 24 (Residue.fixed trial))=2^1512 := by
  have used' : used (gate True) A=1 := by simp [amount]
  have step := Residue.sharp_step order (gate True) A (by omega) (q:=24) (by decide)
  have peak := Residue.fixed_peak order (gate True) A (q:=24) (by decide)
  rw [used'] at step peak
  have exact' := (Residue.fixed_spec trial).2.2.2.2.2 24
  refine ⟨?_,?_,?_,?_,?_,?_,step,exact'.1,exact'.2.2.2.1,peak⟩
  · simpa using cp 17 False
  · simpa using cp 17 True
  · simpa using cost 17 (by decide) False
  · simpa using cost 17 (by decide) True
  · simpa using cost 62 le_rfl False
  · simpa using cost 62 le_rfl True

end
end VerifierLift.PairThreshold
