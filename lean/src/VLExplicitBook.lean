import VLResidueJoint

/-! The exact same syntactic rule pays qN on every run at every scale.
Its one paid product is literally I*I. There is no decomposition
requiring a witness, determinant calculation, or table search. -/
namespace VerifierLift.Residue
noncomputable section
open scoped Classical
open PNP Replay BarrierRoundTrip
open VerifierLift.Lattice (Big Small Cube table used)
variable {n k E q s : ℕ} {D : Type} [Fintype D] [DecidableEq D]

def single (E : ℕ) : Replay.Piece E where
  width := 2^E
  height := 0
  left := 1
  right := 1
  clears := by
    rw [Matrix.one_mul]
    intro i j
    rw [pow_zero,one_mul,Matrix.one_apply]
    split
    · exact ⟨1,by simp⟩
    · exact ⟨0,by simp⟩

def fixed (r : Run E) : Book E where
  run := r
  first := {
    count := 1
    parts := fun _ => single E
    G := -DefectBill.change r
    L := 0
    identity := by
      rw [Fin.sum_univ_one,add_zero,DefectBill.first_eq]
      change 1-DefectBill.change r = (1 : Square E)*1+_
      rw [Matrix.one_mul,sub_eq_add_neg] }
  second := {
    count := 0
    parts := fun _ => single E
    G := DefectBill.change r
    L := 0
    identity := by simp [DefectBill.change] }

theorem fixed_spec (r : Run E) :
    (fixed r).run=r ∧ (fixed r).first.G= -DefectBill.change r ∧
    (fixed r).second.G=DefectBill.change r ∧ (fixed r).first.L=0 ∧
    (fixed r).second.L=0 ∧ ∀ q, Accurate (fixed r) q ∧
      (fixed r).first.price q=q*2^E ∧ (fixed r).second.price q=0 ∧
      (fixed r).total q=q*2^E ∧ (E+1≤q → ∀ v : Book E, Accurate v q →
        (fixed r).total q ≤ v.total q) := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,fun j => ?_⟩
  have a : (fixed r).first.price j=j*2^E := by
    change (∑ _ : Fin 1, (j+0)*2^E) = _
    rw [Fin.sum_univ_one,add_zero]
  have d : (fixed r).second.price j=0 := by
    change (∑ _ : Fin 0, (j+0)*2^E)=0
    exact Finset.sum_of_isEmpty _
  have e : (fixed r).total j=j*2^E := by rw [Book.total,a,d,add_zero]
  refine ⟨?_,a,d,e,fun hq v ok => e.trans_le (Window.total v hq ok)⟩
  constructor
  · intro i k;exact ⟨0,by simp [fixed]⟩
  · intro i k
    change |((0:Square E)+0) i k|≤_
    rw [zero_add,Matrix.zero_apply,abs_zero]
    positivity

theorem fixed_peak (e : Slot E ≃ Port D (Big n k)) (V : Cube n → Prop)
    (A : Finset (Small n k)) (hq : E+1≤q) :
    Nat.card (shared q (fixed (run e V A)))=2^(q*(2^E-used V A)) := by
  let r := run e V A
  have d := (real_slices e V A).2.2
  have grid : Clear 0 (DefectBill.change r) := by
    unfold r;rw [d];exact clear_pack _ (Lattice.thin V A)
  have rank : (DefectBill.change r).rank=used V A := by
    unfold r;rw [d,(square _ _).2]
    exact (Lattice.exact_box (D:=D) V A).1
  have low : Retains (fixed r) q (used V A) :=
    cancelling _ grid (add_zero _) (add_zero _) rank.le _
  have pay := (fixed_spec r).2.2.2.2.2 q
  exact le_antisymm ((estimates e V A hq).1.2 ⟨fixed r,rfl,pay.1,pay.2.2.2.1,rfl⟩) low

theorem joint_peak (parent : Weaving.Supply) (e : Slot (3*s) ≃ Port D (Big n k))
    (V : Cube n → Prop) (A : Finset (Small n k)) (hq : 3*s+1 ≤ q) :
    let u := LapPrice.joint parent (fixed (run e V A))
    u.run=run e V A ∧ u.precise q ∧ u.first.price q=q*2^(3*s) ∧ u.second.price q=0 ∧
    u.charge q=q*2^(3*s) ∧ Nat.card (shared q u.toBook)=2^(q*(2^(3*s)-used V A)) ∧
    ∀ v : ArithmeticTransfer.Joint parent s, v.run=u.run → v.precise q →
      u.charge q≤v.charge q ∧ (v.charge q=u.charge q →
        Nat.card (shared q v.toBook) ≤ Nat.card (shared q u.toBook)) := by
  let u := LapPrice.joint parent (fixed (run e V A))
  obtain ⟨a,b,c,h,_⟩ := (fixed_spec (run e V A)).2.2.2.2.2 q
  have val : Nat.card (shared q u.toBook)=2^(q*(2^(3*s)-used V A)) := fixed_peak e V A hq
  have bill : u.charge q=q*2^(3*s) := h
  refine ⟨rfl,a,b,c,h,val,fun v same ok =>
    ⟨bill.trans_le (Window.joint v hq ok),fun eq => ?_⟩⟩
  rw [val]
  exact (original parent e V A hq).1.2 ⟨v,same,ok,eq.trans bill,rfl⟩

end
end VerifierLift.Residue
