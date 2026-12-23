import CubeSecondHard
import FeedbackControl

/-! The same hidden question occurs on every sufficiently padded own
family, including the fixed negative examples and conditionally the
qualified family. No different clock or verifier is substituted. -/
namespace KnotRoundTrip.Next.Saturation.Mask.Puncture
open Complexity Complexity.TM Complexity.CircuitCode Complexity.SAT
open CoastlineQ.Own Feedback.Native FinalWeave.Cube Drop
open scoped Classical
noncomputable section
variable {j : ℕ} {M : TM j} {q : Polynomial ℕ} {p c x : W} {H : ℕ}

def band (q : Polynomial ℕ) (M : TM j) (H : ℕ) (L : ℕ → Prop) :=
  ∀ x : W,
    let a := reduce M H x
    let p := pairFst a
    let c := pairSnd a
    (∃ pad≥H, L pad ∧ Shore.page M pad=p ∧ ∃ C, Bare.original M pad C ∧ C.encode=c) ∧
      common p c q ∧ (x∈SAT.language ↔ a∈splitLanguage)

theorem cofinal (h : Contract q) (alive : M.qstart≠M.qhalt)
    {L : ℕ → Prop} (all : ∀ pad≥H, L pad) :
    reduce M H∈FP ∧ band q M H L := by
  refine ⟨uniform _ _,fun x => ?_⟩
  obtain ⟨⟨pad,g,u,v⟩,t⟩ := material h alive H x
  exact ⟨⟨pad,g,all _ g,u,v⟩,t⟩

theorem qualified (h : Contract q) (fast : CoastlineQ.Own.fast M) :
    ∃ H, reduce M H∈FP ∧ band q M H (fun pad => Shore.real M pad ∧ Shore.page M pad∉Shore.Q) := by
  obtain ⟨_,_,run,time⟩ := fast
  obtain ⟨H,all⟩ := Shore.cofinal run time
  exact ⟨H,cofinal h (Cylinder.alive M run) (fun n a => ⟨(all n a).1,Shore.no (all n a).1⟩)⟩

theorem negative_control (h : Contract q) :
    let A := Feedback.Native.Example.source
    ∃ H, reduce A H∈FP ∧ band q A H (fun pad => ¬Shore.real A pad ∧ Shore.page A pad∉Shore.Q) := by
  obtain ⟨H,all⟩ := Feedback.Native.Example.arbitrary
  have live : Feedback.Native.Example.source.qstart≠Feedback.Native.Example.source.qhalt :=
    fun e => by contradiction
  exact ⟨H,cofinal h live (fun n a => ⟨(all n a).2.1,(all n a).1.2.1⟩)⟩

theorem positive_control (h : Contract q) :
    ∃ H, reduce Bare.loop H∈FP ∧
      band q Bare.loop H (fun pad => ¬Shore.real Bare.loop pad ∧ Shore.page Bare.loop pad∈Shore.Q) := by
  obtain ⟨s⟩ : Nonempty (Setting Bare.loop) := Mask.setup
  let d := s.margin
  let H := 2^d
  have yes (n : ℕ) (big : H≤n) : Shore.page Bare.loop n∈Shore.Q := by
    have size : d < (PNPBlueprint.FixedAlternation.selfPadded
        (PNPBlueprint.FixedAlternation.nativePackedCompilerTM Bare.loop) n).length.size := by
      apply Nat.lt_size.mpr
      simp only [PNPBlueprint.FixedAlternation.selfPadded,List.length_append,List.length_replicate]
      exact big.trans (Nat.le_add_left ..)
    have enough : Wide.cutoff (machine Bare.loop)≤(Shore.page Bare.loop n).length := by
      have le : Wide.cutoff (machine Bare.loop)≤d := Nat.le_add_left ..
      rw [Shore.page,PNPBlueprint.FixedAlternation.selfPacket,pair_length,Nat.size_eq_bits_len]
      exact le.trans (size.le.trans (Nat.le_add_left ..))
    obtain ⟨C,source⟩ := Wide.loop n enough
    obtain ⟨D,t⟩ := Wide.manufacture source
    exact (Wide.candidates t h).1
  exact ⟨H,cofinal h Bare.active (fun n b => ⟨Bare.unqualified n (yes n b),yes n b⟩)⟩

theorem restricted (s : band q M H (fun pad => Shore.real M pad ∧ Shore.page M pad∉Shore.Q))
    {L : Language} (fast : L∈Complexity.P)
    (answer : ∀ x : W, reduce M H x∈L ↔ reduce M H x∈splitLanguage) :
    Complexity.P=Complexity.NP := by
  have v : SAT.language ≤ₚ L :=
    ⟨_,uniform M H,fun x => (s x).2.2.trans (answer x).symm⟩
  exact SAT.NPHard_language.P_eq_NP_of_mem_P (v.mem_P fast)

end
end KnotRoundTrip.Next.Saturation.Mask.Puncture
