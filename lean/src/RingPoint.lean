import RingPrograms

/-!
Complexity when an address has already been fixed. All reductions
below hit well-formed, two-bit-address K15 boards on which there
is a positive diagonal at every address, even on negative inputs.
-/
namespace Elevator.Circuit
open Complexity LivePairs FixedTests BarrierRoundTrip
open scoped Classical
noncomputable section

def point : Language := {z | completeAt (pairFst z) (pairSnd z)}
def mixed : Language := {z | Static.valid (pairFst z) (pairSnd z) ∧
  twoSides (pairFst z) (pairSnd z)}
def challenge : Language := {z | Static.valid (pairFst (pairFst z)) (pairSnd (pairFst z)) ∧
  path (pairFst (pairFst z)) (pairSnd (pairFst z)) (pairSnd z) ∧ phase (pairSnd z)=true}

theorem path_length {y a w : W} (v : path y a w) : w.length≤y.length+1 := by
  obtain ⟨_,_,h,_⟩ := v
  exact (SAT.ThreeSAT.witness_length_le (pairFst y) _ h).trans
    (Nat.succ_le_succ (pairFst_length_le y))

theorem verification : challenge∈P := by
  have y := mem_FP_comp pairFst_mem_FP pairFst_mem_FP
  have a := mem_FP_comp pairFst_mem_FP pairSnd_mem_FP
  exact FPPred.mem_P ((Static.valid_fp y a).and ((path_fp y a pairSnd_mem_FP).and
    (phase_fp pairSnd_mem_FP)))

theorem mixed_upper : mixed∈NP := by
  apply mem_NP_of_linear_witness verification
  intro z
  simp only [mixed,challenge,Set.mem_ofPred_eq,pairFst_pair,pairSnd_pair]
  constructor
  · rintro ⟨s,h⟩
    obtain ⟨w,p,q⟩ := h true
    exact ⟨w,(path_length p).trans (Nat.succ_le_succ (pairFst_length_le z)),s,p,q⟩
  · rintro ⟨w,_,s,p,q⟩
    refine ⟨s,fun b => ?_⟩
    cases b
    · exact base_seen s
    · exact ⟨_,p,q⟩

theorem point_upper : point∈coNP := by
  apply mem_complClass.mpr
  apply mem_NP_of_linear_witness (P_compl public_P)
  intro z
  simp only [point,matrix,Set.mem_compl_iff,Set.mem_ofPred_eq,pairFst_pair,pairSnd_pair]
  constructor
  · intro no
    by_cases s : Static.valid (pairFst z) (pairSnd z)
    · obtain ⟨w,p,t⟩ := not_not.mp (mt (at_address s).1.mpr no) true
      exact ⟨w,(path_length p).trans (Nat.succ_le_succ (pairFst_length_le z)),(reject s _).mpr ⟨p,t⟩⟩
    · exact ⟨[],Nat.zero_le _,fun h => s h.1⟩
  · rintro ⟨w,_,bad⟩ h
    exact bad ((uniform_test _ _).mp h w)

theorem planted {L : Language} (ok : L∈NP) :
    ∃ f∈FP, ∀ x : W,
      Shores.linked (f x) ∧ (∀ a : W, a.length=2 →
        Static.valid (f x) a ∧ (twoSides (f x) a ↔ x∈L) ∧ (completeAt (f x) a ↔ x∉L)) := by
  have D : pairFst ⁻¹' L∈NP := mem_NP_preimage pairFst_mem_FP ok
  obtain ⟨f,fp,all⟩ := Shores.free_family D (UnaryFn.const 2)
    (fun _ => by decide) (fun _ => by decide)
  refine ⟨f,fp,fun x => ?_⟩
  obtain ⟨l,len,h⟩ := all x
  refine ⟨l,fun a e => ?_⟩
  have v := (len a).mpr e
  have t := (on_linked l v).1.trans (h a v)
  simp only [Set.mem_preimage,pairFst_pair] at t
  exact ⟨(l _ v).1,t,(at_address (l _ v).1).1.trans (not_congr t)⟩

theorem hardest : NPComplete mixed ∧ coNPComplete point := by
  refine ⟨⟨mixed_upper,?_⟩,point_upper,?_⟩
  · intro L h
    obtain ⟨f,p,law⟩ := planted h
    refine ⟨_,mem_FP_pair p (constFn_mem_FP [false,false]),fun x => ?_⟩
    obtain ⟨s,e,_⟩ := (law x).2 [false,false] rfl
    simp only [mixed,Set.mem_ofPred_eq,pairFst_pair,pairSnd_pair,and_iff_right s,e]
  · intro L h
    obtain ⟨f,p,law⟩ := planted (mem_complClass.mp h)
    refine ⟨_,mem_FP_pair p (constFn_mem_FP [false,false]),fun x => ?_⟩
    have e := ((law x).2 [false,false] rfl).2.2
    simp only [point,Set.mem_ofPred_eq,pairFst_pair,pairSnd_pair,e,Set.mem_compl_iff,not_not]

/-- Giving the middle an efficient accessor to the *evaluated*
support bit on every valid input would already settle the problem. -/
def available := ∃ D : Language, D∈P ∧ ∀ y a, Static.valid y a →
  (pair y a∈D ↔ seen y a true)

theorem available_iff : available ↔ P=NP := by
  constructor
  · rintro ⟨D,e,p⟩
    obtain ⟨f,h,q⟩ := planted SAT.ThreeSAT.language_mem_NP
    apply SAT.ThreeSAT.NPHard_language.P_eq_NP_of_mem_P
    have red : SAT.ThreeSAT.language ≤ₚ D := by
      refine ⟨_,mem_FP_pair h (constFn_mem_FP [false,false]),fun x => ?_⟩
      obtain ⟨s,iffAt,_⟩ := (q x).2 [false,false] rfl
      rw [p _ _ s,← iffAt]
      refine ⟨fun t => t true,fun t b => ?_⟩
      cases b
      · exact base_seen s
      · exact t
    exact red.mem_P e
  · intro eq
    refine ⟨mixed,eq.symm ▸ mixed_upper,fun y a v => ?_⟩
    simp only [mixed,Set.mem_ofPred_eq,pairFst_pair,pairSnd_pair,and_iff_right v]
    refine ⟨fun t => t true,fun t b => ?_⟩
    cases b
    · exact base_seen v
    · exact t

end
end Elevator.Circuit
#print axioms Elevator.Circuit.hardest
#print axioms Elevator.Circuit.available_iff
