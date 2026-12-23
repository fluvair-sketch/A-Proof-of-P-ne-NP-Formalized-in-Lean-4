import VLAlignedBook
import VLQuota

/-!
An equivalent condition directly on minimum-price original histories.
If even one corner is true, every precise qN book loses a specified
fraction of the simultaneous residue information. The very same fixed
coefficient rule attains equality, in both the positive and zero cases.
There is no asserted separation in this file.
-/
namespace VerifierLift.Aligned
noncomputable section
open scoped Classical
open PNP Replay Complexity
open Source (Word)
open VerifierLift.Lattice (Cube)
variable {a t : ℕ} {f : Word → Word} {y : Word}

def TightLoss (t : ℕ) (V : Cube a → Prop) :=
  let q := bits t a
  ∀ v : Book (E t a), v.run=history t V → Accurate v q → v.total q=q*N t a →
    Nat.card (Residue.shared q v)^(2*t) ≤ 2^(q*((t+1)*N t a))

private theorem ratio (ht : 2≤t) (a : ℕ) :
    (N t a-gain t a)*(2*t) ≤ (t+1)*N t a := by
  obtain ⟨le,cap⟩ := proportion t a
  rw [Nat.sub_mul,one_mul] at le
  have pos : N t a≤t*N t a := Nat.le_mul_of_pos_left _ (by omega)
  have d : 2*t*gain t a ≤ t*N t a := by
    rw [mul_comm 2 t,mul_assoc]
    exact Nat.mul_le_mul_left _ cap
  rw [Nat.sub_mul,mul_comm (N t a),mul_comm (gain t a),Nat.add_mul t 1 (N t a),one_mul]
  rw [mul_assoc 2 t (N t a)]
  omega

theorem loss_iff (ht : 2≤t) (V : Cube a → Prop) :
    TightLoss t V ↔ ∃ w, V w := by
  have hq := (precision t a).2.2
  let q := bits t a
  have pos : 0<q := by unfold q;omega
  constructor
  · intro all
    by_contra no
    have z : excess t V=0 := by rw [excess,ite_eq_right no]
    obtain ⟨ok,p,sz⟩ := canonical t V hq
    have test := all (Residue.fixed (history t V)) rfl ok p
    rw [sz,z,Nat.sub_zero,← pow_mul,mul_assoc] at test
    have np : 0<N t a := by unfold N;positivity
    have gt : (t+1)*N t a < N t a*(2*t) := by
      rw [mul_comm (N t a)]
      exact Nat.mul_lt_mul_of_pos_right (by omega) np
    exact not_lt_of_ge test (Nat.pow_lt_pow_right (by decide) (Nat.mul_lt_mul_of_pos_left gt pos))
  · rintro yes v same ok bill
    have cap := (payments t V hq).1.2 ⟨v,same,ok,bill,rfl⟩
    rw [excess,ite_eq_left yes] at cap
    apply (Nat.pow_le_pow_left cap (2*t)).trans
    rw [← pow_mul,mul_assoc]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (ratio ht a))

theorem root (ht : 2≤t) (x : Word) :
    TightLoss t (Lattice.cert x) ↔ x ∈ SAT.ThreeSAT.language :=
  (loss_iff ht _).trans (Lattice.cert_iff x)

def decision (t : ℕ) : Language := {x | TightLoss t (Lattice.cert x)}

theorem complete (ht : 2≤t) : NPComplete (decision t) := by
  have h : decision t = SAT.ThreeSAT.language := Set.ext (root ht)
  rw [h]
  exact SAT.ThreeSAT.NPComplete_language

theorem fault (ht : 2≤t) (f : Word → Word) (y : Word) :
    TightLoss t (Fault.predicate f y) ↔ Fault.High t f y :=
  (loss_iff ht _).trans ((Fault.nonzero f y).trans (Fault.jump ht f y).symm)

def Pressure (t : ℕ) :=
  ∀ f ∈ FP, Known.correct f → ∀ L : ℕ, ∃ y ∈ Anchor.visible,
    L≤y.length ∧ TightLoss t (Fault.predicate f y)

theorem endpoint (ht : 2≤t) :
    NPComplete (decision t) ∧
    (∀ f, Known.Shared f → ∀ x m, TightLoss t (Fault.predicate f (Anchor.board (m+2) x))) ∧
    (∀ L : ℕ, ∃ f ∈ FP, Known.correct f ∧ ∀ y : Word, y.length≤L →
      ¬TightLoss t (Fault.predicate f y)) ∧
    (Pressure t ↔ P≠NP) ∧ (ArithmeticTransfer.SourceTransfer ↔ Pressure t) := by
  have same : Pressure t ↔ Fault.Strong t := by
    unfold Pressure Fault.Strong
    simp_rw [fault ht]
  refine ⟨complete ht,fun _ common x m =>
    (fault ht _ _).mpr (Fault.shared ht common x m).2.2,fun L => ?_,
    same.trans (Fault.strength ht),(Fault.conclusion ht).2.2.2.2.2.2.trans same.symm⟩
  obtain ⟨g,hg,c,ok⟩ := Known.any_finite_length L
  exact ⟨g,hg,c,fun y len bad =>
    (Fault.jump ht _ _).mp ((fault ht _ _).mp bad) (ok y len).1⟩

end
end VerifierLift.Aligned
