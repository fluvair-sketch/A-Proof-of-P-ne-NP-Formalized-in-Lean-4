import VLCrossSmall
import VLSingleAccess

/-!
Exactly which family is left after the rank test? It suffices to
challenge probes already reproducing the full equality matrix on an
infinite public family. There exists such a probe in the original
model unconditionally. The restriction alone does not decide SAT.
-/
namespace VerifierLift.Cross
noncomputable section
open scoped Classical
open Complexity PNP PNP.TriangleSimulation BarrierRoundTrip
open DefectTensor (Axis)
open Single (read fails conflict law)
variable {c : Probe}

def Full (c : Probe) :=
  0<c.degree ∧ ∀ n, mask (segment (tape n) c)=1

theorem all_rank (h : Full c) (n : ℕ) : channel (tape n) c=2^n := by
  rw [channel,h.2,Matrix.rank_one,card]

theorem disjoint (h : Full c) : ¬elementary c := by
  intro e
  exact not_lt_of_ge ((all_rank h c.size).ge.trans (per_table e c.size)) Nat.lt_two_pow_self

theorem problem (a : elementary c) : conflict c := by
  have room : ([c].map Probe.size).prod<2^c.size := by simpa using Nat.lt_two_pow_self (n:=c.size)
  obtain ⟨s,t,y,n,e⟩ := loss [c] (by simpa using a) room
  have r : c.answer (tape _ s t)=c.answer (tape _ s s) := (List.cons.inj e).1
  exact ⟨_,_,y,n,r.symm⟩

theorem needed (d : 0<c.degree) (e : ¬conflict c) : Full c := by
  refine ⟨d,fun n => ?_⟩
  ext i j
  by_cases h : i=j
  · simp [mask,h,Matrix.one_apply]
  have apart : segment (tape n) c i j≠segment (tape n) c i i := by
    intro eq
    exact e ⟨_,_,(labels i i).mpr rfl,mt (labels i j).mp (Ne.symm h),eq.symm⟩
  simp [mask,h,apart]

theorem cutoff :
    (∃ c : Probe, Full c) ∧
    (∀ c : Probe, Full c → 3≤c.size ∧ ¬weak c ∧ ¬absorbing c) ∧
    (ArithmeticTransfer.SourceTransfer ↔ ∀ c : Probe, Full c → conflict c) ∧
    (P≠NP ↔ ∀ c : Probe, Full c → fails c) := by
  obtain ⟨p,d,g⟩ := separator
  refine ⟨⟨p,d,fun n => (g n).2.1⟩,?_,?_,?_⟩
  · intro c h
    have bad := disjoint h
    exact ⟨le_of_not_gt (fun a => bad ⟨h.1,Or.inl (by omega)⟩),
      fun a => bad ⟨h.1,Or.inr (Or.inl a)⟩,fun a => bad ⟨h.1,Or.inr (Or.inr a)⟩⟩
  · refine ⟨fun sep c h => Single.some_conflict sep c h.1,fun every => Single.scalar.1.mpr ?_⟩
    intro c pos
    by_contra no
    exact no (every c (needed pos no))
  · refine ⟨fun sep c h => Single.scalar.2.1.mp sep c h.1,fun every => Single.scalar.2.1.mpr ?_⟩
    intro c pos
    by_cases z : conflict c
    · exact z.failure
    · exact every c (needed pos z)

end
end VerifierLift.Cross
