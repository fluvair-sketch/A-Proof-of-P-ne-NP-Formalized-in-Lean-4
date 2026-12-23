import VLManyPrice
import VLExplicitBook

/-!
Actual two-bill replay of the linearly combined permutation data,
after the fixed 20/19 reflection. The same elementary bill attains
both the old minimum and the maximal common residue count.
-/
namespace VerifierLift.Many
noncomputable section
open scoped Classical
open PNP Replay BarrierRoundTrip
variable {D I U : Type} [Fintype I] [Fintype D] [DecidableEq D] [DecidableEq I]
  {E n q : ℕ}

theorem data_rank (S : Finset I) : (data S).rank=S.card := by
  let d : I → ℝ := fun i => if i∈S then 1 else 0
  have eq : data S=Matrix.diagonal d := by
    ext i j
    by_cases e : i=j
    · subst j;simp [data,d]
    · simp [data,d,e]
  rw [eq,Matrix.rank_diagonal]
  let e : {i // d i≠0} ≃ ↥S :=
    Equiv.subtypeEquivRight (fun i => by simp [d])
  exact (Fintype.card_congr e).trans (Fintype.card_coe _)

def run (e : Slot E ≃ Port D I) (S : Finset I) : Run E where
  replay := ⟨1,fun _ => 1⟩
  fast := ⟨1,fun _ => 1+Residue.pack e (data S)⟩

theorem change_eq (e : Slot E ≃ Port D I) (S : Finset I) :
    (run e S).F=1 ∧ (run e S).Zhat=1+Residue.pack e (data S) ∧
    DefectBill.change (run e S)=Residue.pack e (data S) := by
  have lo : (run e S).F=1 := by
    change (∑ _ : Fin 1, (1:Square E))=1
    rw [Fin.sum_univ_one]
  have hi : (run e S).Zhat=1+Residue.pack e (data S) := by
    change (∑ _ : Fin 1, ((1:Square E)+Residue.pack e (data S)))=_
    rw [Fin.sum_univ_one]
  exact ⟨lo,hi,by rw [DefectBill.change,lo,hi,add_sub_cancel_left]⟩

theorem actual (e : Slot E ≃ Port D I) (V : I → U → Prop) :
    ∃ w : ↥(active V) → U, (∀ i, V i.val (w i)) ∧
    let T := Reflect.across (collect (active V) w (panel D V))
    (run e (active V)).F=(T Pencil.a).submatrix e e ∧
    (run e (active V)).Zhat=(T Pencil.c).submatrix e e := by
  choose f hf using fun i : ↥(active V) => activated.mp i.property
  refine ⟨f,hf,?_⟩
  dsimp only
  rw [measure _ hf,(change_eq _ _).1,(change_eq _ _).2.1,(Pencil.marks _).1]
  have last : Pencil.encode D (data (active V)) Pencil.c=1+Pencil.twist D (data (active V)) := rfl
  rw [last]
  constructor <;> ext i j <;> simp [Matrix.one_apply,e.injective.eq_iff,Residue.pack]

def peak (e : Slot E ≃ Port D I) (S : Finset I) (q : ℕ) :=
  Nat.card (Residue.shared q (Residue.fixed (run e S)))

theorem computed (e : Slot E ≃ Port D I) (S : Finset I) (hq : E+1≤q) :
    peak e S q=2^(q*(2^E-S.card)) ∧ Residue.both (run e S) q S.card ∧
    Accurate (Residue.fixed (run e S)) q ∧
    (Residue.fixed (run e S)).total q=q*2^E := by
  have rep := (change_eq e S).2.2
  have rank : (data S).rank=Fintype.card ↥S := (data_rank S).trans (Fintype.card_coe _).symm
  obtain ⟨_,_,_,_,_,_,h⟩ := Residue.packed (run e S) e _ rep (small _) (dual S) rank
  have same := ((h q).2.2.2.2 hq).2
  rw [data_rank] at same
  obtain ⟨a,_,_,p,_⟩ := (Residue.fixed_spec (run e S)).2.2.2.2.2 q
  have cap := same.2 ⟨Residue.fixed _,rfl,a,p,rfl⟩
  have d : Residue.Clear 0 (DefectBill.change (run e S)) := by
    rw [rep];exact Residue.clear_pack _ (small S)
  have k : (DefectBill.change (run e S)).rank=S.card := by
    rw [rep,(Residue.square _ _).2,data_rank]
  have low : Residue.Retains (Residue.fixed (run e S)) q S.card :=
    Residue.cancelling _ d (add_zero _) (add_zero _) k.le _
  exact ⟨le_antisymm cap low,same,a,p⟩

theorem original (s : Weaving.Supply) (e : Slot (3*n) ≃ Port D I) (S : Finset I)
    (hq : 3*n+1≤q) :
    let u := LapPrice.joint s (Residue.fixed (run e S))
    u.precise q ∧ u.charge q=q*2^(3*n) ∧
    Nat.card (Residue.shared q u.toBook)=2^(q*(2^(3*n)-S.card)) ∧
    ∀ v : ArithmeticTransfer.Joint s n, v.run=u.run → v.precise q →
      u.charge q≤v.charge q ∧ (v.charge q=u.charge q →
        Nat.card (Residue.shared q v.toBook) ≤ Nat.card (Residue.shared q u.toBook)) := by
  obtain ⟨a,b,c,d⟩ := computed e S hq
  refine ⟨c,d,a,fun v same good => ⟨d.trans_le (Window.joint v hq good),fun h => ?_⟩⟩
  exact (b.2 ⟨v.toBook,same,good,h.trans d,rfl⟩).trans_eq a.symm

end
end VerifierLift.Many
