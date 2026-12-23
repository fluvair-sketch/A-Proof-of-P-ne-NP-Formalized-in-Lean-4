import VLLoopUniform
import PositiveKernel

/-!
The one nonzero price difference leaving the root has a unique
opposite difference at the least positive candidate. The max and
min address are kept distinct in the statements.
-/
namespace VerifierLift.Loop
noncomputable section
open scoped Classical
open Complexity Complexity.SAT BarrierRoundTrip
open Thread (candidate)
open Source (Word)
variable {x a b w : Word} {q : ℕ}

def Least (x a : Word) := live x a ∧ ∀ b, live x b → a ≤ b
theorem least (sat : x ∈ ThreeSAT.language) : ∃! a, Least x a := by
  obtain ⟨a,h⟩ := (exists_live x).mpr sat
  have non : (real x).Nonempty := ⟨a,real_mem.mpr h⟩
  let t := (real x).min' non
  have hit := real_mem.mp (Finset.min'_mem _ non)
  have below (b) (ok : live x b) : t ≤ b := Finset.min'_le _ _ (real_mem.mpr ok)
  exact ⟨t,⟨hit,below⟩,fun b l => le_antisymm (l.2 t hit) (below b l.1)⟩

theorem gap_at (h : Least x a) : (¬∃ w, H x a w) ∧ (∃ w, Prow x a w) := by
  refine ⟨?_,(public_answer _ _).mpr h.1⟩
  rintro ⟨w,hp⟩
  exact (not_lt_of_ge (h.2 w hp.1)) ((hp.2.resolve_left h.1.2).2)

theorem closes (h : Least x a) : perm x a = root x := by
  have e := (maps (match_perm x a)).mp h.1.1
  by_contra ne
  have hp := (public_answer _ _).mpr (show live x (perm x a) from ⟨e,ne⟩)
  rw [← row] at hp
  exact (gap_at h).1 hp

theorem same_elsewhere (h : Least x a) (nz : b ≠ root x) (notA : b ≠ a) :
    (∃ w, H x b w) ↔ (∃ w, Prow x b w) := by
  rw [public_answer]
  constructor
  · rintro ⟨_,p⟩
    exact ⟨(p.2.resolve_left nz).1,nz⟩
  · intro ok
    exact ⟨a,h.1,Or.inr ⟨ok.1,lt_of_le_of_ne (h.2 b ok) (Ne.symm notA)⟩⟩

theorem at_unit {U : Type} {V : U → Prop} (hq : 7 ≤ q) :
    IsLeast {k | Pay (tensor V) q k} (if ∃ w, V w then q*20 else q*19) := by
  have opt := seven V hq
  rw [optimum,flag] at opt
  split
  · next yes => rw [ite_eq_left yes] at opt;exact opt
  · next no => rw [ite_eq_right no] at opt;exact opt

def amount (q : ℕ) (V : Word → Prop) := q * optimum V

theorem price_pair (sat : x ∈ ThreeSAT.language) (q : ℕ) :
    ∃! a, Least x a ∧ perm x a = root x ∧
      amount q (H x (root x)) = q*20 ∧ amount q (Prow x (root x)) = q*19 ∧
      amount q (H x a) = q*19 ∧ amount q (Prow x a) = q*20 ∧
      ∀ b, b ≠ root x → b ≠ a → amount q (H x b) = amount q (Prow x b) := by
  obtain ⟨a,small,unique⟩ := least sat
  obtain ⟨no,yes⟩ := gap_at small
  have hz := (root_answer x).mpr sat
  have pz : ¬∃ w, Prow x (root x) w := fun ⟨_,h⟩ => P_base h
  refine ⟨a,⟨small,closes small,?_,?_,?_,?_,?_⟩,fun b t => unique b t.1⟩
  · simp [amount,optimum,flag,hz]
  · simp [amount,optimum,flag,pz]
  · simp [amount,optimum,flag,no]
  · simp [amount,optimum,flag,yes]
  · intro b nz ne
    simp only [amount,optimum,flag,same_elsewhere small nz ne]

theorem aggregate (x : Word) (q : ℕ) :
    ∑ a ∈ key x, amount q (H x a) = ∑ a ∈ key x, amount q (Prow x a) := by
  apply Finset.sum_nbij' (perm x) (perm x).symm
  · intro a h
    exact key_mem.mpr ((maps (match_perm _ _)).mp (key_mem.mp h))
  · intro a h
    have e := maps (match_perm x ((perm x).symm a))
    rw [Equiv.apply_symm_apply] at e
    exact key_mem.mpr (e.mpr (key_mem.mp h))
  · exact fun _ _ => Equiv.symm_apply_apply _ _
  · exact fun _ _ => Equiv.apply_symm_apply _ _
  · intro a _
    rw [row]

theorem actual_kernel {y : Word} (b : Positive.compiled x y) :
    Positive.parity y (root x) true = true ↔ ¬ ∃ w, H x (root x) w := by
  have p := Thread.allowed.mpr (Thread.fallback x).1
  have f := ((Positive.boundary b p).1).trans (Boundary.sample x).2.1
  rw [root_answer]
  exact f

end
end VerifierLift.Loop
