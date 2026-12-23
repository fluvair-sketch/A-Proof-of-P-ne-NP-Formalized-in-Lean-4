import PositivePacket

/-! "I have a valid positive bundle" and "no other witness could
supply another label" are distinct tasks. Exact coverage at h is
automatic; proving exact coverage of an arbitrary submitted bundle
is coNP-complete. -/
namespace BarrierRoundTrip.Positive
open Complexity
open Stars (W)
open Thread (candidate best)
open Shores (SAT3 repeated)
open scoped Classical
noncomputable section

def exhaustive (x a w : W) := validPacket x a w ∧
  ∀ s t, active true x a s t → listed a w s t

theorem characterized {x a w : W} (p : validPacket x a w) :
    exhaustive x a w ↔ pairFst w≠a ∨ best x a := by
  have c := p.1.2.1
  have le := p.1.2.2
  constructor
  · rintro ⟨_,all⟩
    by_cases eq : pairFst w=a
    · refine Or.inr ⟨eq ▸ c,fun b cb => le_of_not_gt (fun lt => ?_)⟩
      have yes : active true x a true true :=
        ⟨b,⟨p.1.1,cb,lt.le⟩,fun _ => lt⟩
      exact (not_lt_of_ge eq.le) ((mandatory p).2.2.2.mp (all _ _ yes))
    · exact Or.inl eq
  · intro e
    refine ⟨p,fun s t act => (complete_list p _ _).mpr ⟨p.1,fun on => ?_⟩⟩
    rcases e with ne|top
    · exact lt_of_le_of_ne le (Ne.symm ne)
    · exact (lt_irrefl _ (((all_at_once top true a s t).mp act).2 on)).elim
     
theorem full_self (x a : W) : exhaustive x a (self (pair x a)) ↔ best x a := by
  by_cases c : candidate x a
  · rw [characterized ((self_test _ _).mpr c),self,pairSnd_pair,(code _ _).1]
    simp
  · exact iff_of_false (fun p => c ((self_test _ _).mp p.1)) (fun h => c h.1)

theorem all_by_max {x h a : W} (m : best x h) (yesAt : yes x a) :
    exhaustive x a (pack a h) := by
  have e := (accepts m a).mp yesAt
  have q := (packed x a h).mpr ⟨e.1,m.1,e.2⟩
  refine ⟨q,fun s t hit => (complete_list q _ _).mpr ?_⟩
  rw [(code _ _).1]
  exact (all_at_once m _ _ _ _).mp hit

def checkAll : Language := {z |
  exhaustive (pairFst (pairFst z)) (pairSnd (pairFst z)) (pairSnd z)}

private theorem peak_pair (x a : W) :
    pair x a ∈ Boundary.peak ↔ best x a := by
  simp [Boundary.peak]

theorem check_upper : checkAll ∈ coNP := by
  let y := SAT.ThreeSAT.fallbackEncoding
  let good := pair y (repeated y false)
  let bad := pair y []
  have goodAt : good ∈ Boundary.peak :=
    (peak_pair _ _).mpr (Thread.zero_case SAT.ThreeSAT.fallbackEncoding_not_mem_language)
  have badAt : bad ∉ Boundary.peak := by
    intro hit
    have size := ((peak_pair _ _).mp hit).1.1
    simp [Shores.span] at size
  let x := fun z : W => pairFst (pairFst z)
  let a := fun z : W => pairSnd (pairFst z)
  let b := fun z : W => pairFst (pairSnd z)
  let reduce := fun z : W => if validPacket (x z) (a z) (pairSnd z)
    then (if b z=a z then pair (x z) (a z) else good) else bad
  have fx : x ∈ FP := mem_FP_comp pairFst_mem_FP pairFst_mem_FP
  have fa : a ∈ FP := mem_FP_comp pairFst_mem_FP pairSnd_mem_FP
  have fb : b ∈ FP := mem_FP_comp pairSnd_mem_FP pairFst_mem_FP
  have fast : reduce ∈ FP := (valid_fp fx fa pairSnd_mem_FP).ite_mem_FP
    ((Board.eq_fp fb fa).ite_mem_FP (mem_FP_pair fx fa) (constFn_mem_FP good)) (constFn_mem_FP bad)
  have same : checkAll=reduce ⁻¹' Boundary.peak := by
    ext z
    change exhaustive (x z) (a z) (pairSnd z) ↔ reduce z ∈ Boundary.peak
    unfold reduce
    by_cases p : validPacket (x z) (a z) (pairSnd z)
    · rw [characterized p,ite_eq_left p]
      change (b z ≠ a z ∨ best (x z) (a z)) ↔ _
      by_cases eq : b z=a z
      · rw [ite_eq_left eq,peak_pair];simp [eq]
      · rw [ite_eq_right eq]
        exact iff_of_true (Or.inl eq) goodAt
    · rw [ite_eq_right p]
      exact iff_of_false (fun h => p h.1) badAt
  rw [same]
  exact mem_complClass.mpr (mem_NP_preimage fast (mem_complClass.mp Boundary.co_complete.1))

theorem check_complete : coNPComplete checkAll := by
  have make := mem_FP_pair pairFst_mem_FP pairSnd_mem_FP
  refine ⟨check_upper,Boundary.co_complete.2.of_reduction
    ⟨_,mem_FP_pair make (mem_FP_comp make self_fp),fun z => ?_⟩⟩
  simpa only [Boundary.peak,Set.mem_ofPred_eq,checkAll,pairFst_pair,pairSnd_pair,
    Function.comp_apply] using (full_self (pairFst z) (pairSnd z)).symm

def give := ∃ f ∈ FP, ∀ x a, yes x a → validPacket x a (f (pair x a))
def giveAll := ∃ f ∈ FP, ∀ x a, yes x a → exhaustive x a (f (pair x a))

theorem fast_if (eq : P=NP) : giveAll := by
  obtain ⟨H,fh,works⟩ := Boundary.selector_iff.mpr eq
  refine ⟨_,pack_fp pairSnd_mem_FP (mem_FP_comp pairFst_mem_FP fh),fun x a y => ?_⟩
  simp only [pairFst_pair,pairSnd_pair,Function.comp_apply]
  exact all_by_max ((Boundary.one_word _ _).mp (works x)) y

theorem from_one (solves : give) : P=NP := by
  obtain ⟨f,ff,all⟩ := solves
  apply complete.2.P_eq_NP_of_mem_P
  have pick := mem_FP_comp (mem_FP_pair pairFst_mem_FP pairSnd_mem_FP) ff
  apply FPPred.mem_P
  apply (valid_fp pairFst_mem_FP pairSnd_mem_FP pick).of_iff
  intro z
  exact ⟨fun p => (projection _ _).mp ⟨_,p⟩,fun h => all _ _ h⟩

theorem search :
    (give ↔ P=NP) ∧ (giveAll ↔ P=NP) := by
  have forget : giveAll → give := fun ⟨f,ff,h⟩ => ⟨f,ff,fun x a p => (h x a p).1⟩
  exact ⟨⟨from_one,fun eq => forget (fast_if eq)⟩,⟨fun h => from_one (forget h),fast_if⟩⟩

end
end BarrierRoundTrip.Positive
#print axioms BarrierRoundTrip.Positive.full_self
#print axioms BarrierRoundTrip.Positive.all_by_max
#print axioms BarrierRoundTrip.Positive.check_complete
#print axioms BarrierRoundTrip.Positive.search
