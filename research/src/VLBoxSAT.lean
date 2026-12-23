import VLBoxGap

/-!
The input of the two decision languages is the raw 3-SAT word, not
a dense list of tensor entries.  The threshold refers to the optimum
over all real factors (or over all precise weighted joint bills).
-/
namespace VerifierLift.Lattice
noncomputable section
open scoped Classical
open Complexity Complexity.SAT
open Source (Word)
variable {x : Word} {n k t q : ℕ}

def cert (x : Word) (w : Cube (x.length+1)) :=
  ThreeSAT.Witness x (List.ofFn w)

theorem cert_iff (x : Word) : (∃ w, cert x w) ↔ x ∈ ThreeSAT.language := by
  constructor
  · rintro ⟨w,ok⟩
    exact (ThreeSAT.mem_language_iff_witness _).mpr ⟨_,ok⟩
  intro yes
  obtain ⟨w,⟨φ,e,le,ok⟩,legal⟩ := (ThreeSAT.mem_language_iff_witness _).mp yes
  let z := w ++ List.replicate (x.length+1-w.length) false
  have size : z.length=x.length+1 := by
    unfold z
    simp only [List.length_append,List.length_replicate]
    omega
  obtain ⟨v,hv⟩ := Area.recode z size
  refine ⟨v,?_⟩
  rw [cert,hv]
  exact ⟨⟨φ,e,size.le,(CNF.eval_append_replicate_false _ _ _).trans ok⟩,legal⟩

theorem gap (V : Cube (n+1) → Prop) (ht : 2≤t) (e : k=lengthAt t (n+1)) :
    (∃ w, V w) ↔ (3*t-1)*dim (n+1) k ≤ 2*t*amount k V := by
  by_cases v : ∃ w, V w
  · rw [amount,ite_eq_left v,e]
    exact iff_of_true v (ratio _ _ (by omega))
  · rw [amount,ite_eq_right v,add_zero]
    refine iff_of_false v ?_
    have d : 0<dim (n+1) k := by unfold dim;omega
    exact not_le_of_gt (Nat.mul_lt_mul_of_pos_right (by omega) d)

def highRank (t : ℕ) : Language := {x |
  let n := x.length+1
  let k := lengthAt t n
  ∀ r, Width (full k (cert x)) r → (3*t-1)*dim n k ≤ 2*t*r}

def highPrice (t : ℕ) : Language := {x |
  let n := x.length+1
  let k := lengthAt t n
  let q := bits n k
  ∀ u : Joint (full k (cert x)), u.precise q → (3*t-1)*dim n k*q ≤ 2*t*u.cost q}

theorem ranks (ht : 2≤t) : highRank t = ThreeSAT.language := by
  ext x
  let k := lengthAt t (x.length+1)
  have v := (formula k (cert x)).2.1
  have g := (cert_iff x).symm.trans (gap (cert x) ht rfl)
  exact ⟨fun h => g.mpr (h _ v.1),fun h _ w =>
    (g.mp h).trans (Nat.mul_le_mul_left _ (v.2 w))⟩

theorem prices (ht : 2≤t) : highPrice t = ThreeSAT.language := by
  ext x
  let n := x.length+1
  let k := lengthAt t n
  let q := bits n k
  have p : 0<q := by unfold q bits;omega
  have v := (formula k (cert x)).2.2 q le_rfl
  have g := (cert_iff x).symm.trans (gap (cert x) ht rfl)
  change (∀ u : Joint (full k (cert x)), u.precise q → (3*t-1)*dim n k*q ≤ 2*t*u.cost q) ↔ _
  constructor
  · intro all
    obtain ⟨u,ok,c⟩ := v.1
    have h := all u ok
    rw [c,mul_comm q (amount _ _),← mul_assoc] at h
    exact g.mpr (Nat.le_of_mul_le_mul_right h p)
  · intro sat u good
    have lo := v.2 (show Pay (full k (cert x)) q (u.cost q) from ⟨u,good,rfl⟩)
    apply le_trans _ (Nat.mul_le_mul_left (2*t) lo)
    rw [mul_comm q (amount _ _),← mul_assoc]
    exact Nat.mul_le_mul_right _ (g.mp sat)

theorem complete (ht : 2≤t) :
    NPComplete (highRank t) ∧ NPComplete (highPrice t) ∧
    (highPrice t ∈ P ↔ P=NP) ∧
    (PNP.ArithmeticTransfer.SourceTransfer ↔ highPrice t ∉ P) := by
  have iff' : ThreeSAT.language ∈ P ↔ P=NP :=
    ⟨ThreeSAT.NPHard_language.P_eq_NP_of_mem_P,fun h => h.symm ▸ ThreeSAT.language_mem_NP⟩
  rw [prices ht,ranks ht]
  exact ⟨ThreeSAT.NPComplete_language,ThreeSAT.NPComplete_language,iff',
    BarrierRoundTrip.Positive.Lap.r1_strength.trans (not_congr iff'.symm)⟩

end
end VerifierLift.Lattice
