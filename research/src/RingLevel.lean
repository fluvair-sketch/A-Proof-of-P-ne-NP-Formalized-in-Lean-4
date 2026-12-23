import RingAddress

/-!
The two quantifiers can be audited directly.  A physical challenge
is one string v.  A K15 matching plate has a unique filling exactly
when the two phases agree, so this part is a P test.  No hidden
existential response depending on v is needed.
-/
namespace Elevator.Circuit
open Complexity LivePairs FixedTests SecondExchange BarrierRoundTrip
open scoped Classical
noncomputable section

theorem can_cut (y a : W) :
    (completeAt y a ↔ rotation y a) ∧ (completeAt y a ↔ reverse y a) ∧
    (somePair y a ↔ Static.valid y a) := by
  by_cases s : Static.valid y a
  · have h := cuts s
    exact ⟨h.2.1,h.2.2.1,fun p => p.1,fun _ => h.1⟩
  · simp [completeAt,rotation,reverse,somePair,s]

def pointwise (y a : W) := Static.valid y a ∧
  ∀ v, path y a v → ∃ u, path y a u ∧ fitsAt y a u v

theorem per_challenge (y a : W) : pointwise y a ↔ somePair y a := by
  rw [(can_cut y a).2.2]
  exact ⟨fun h => h.1,fun s => ⟨s,fun v p => ⟨v,p,(join s p p).mpr rfl⟩⟩⟩

theorem local_iff (y : W) : y∈localPair ↔ ∃ a, Static.valid y a :=
  exists_congr fun a => (can_cut y a).2.2

theorem local_complete : NPComplete localPair := by
  constructor
  · let V : Language := {t | Static.valid (pairFst t) (pairSnd t)}
    have fp : V∈P := FPPred.mem_P (Static.valid_fp pairFst_mem_FP pairSnd_mem_FP)
    have eq : localPair=polyExistsLang Polynomial.X V := by
      ext y
      rw [local_iff]
      simp only [V,mem_polyExistsLang,Polynomial.eval_X,Set.mem_ofPred_eq,pairFst_pair,pairSnd_pair]
      exact exists_congr fun a => ⟨fun v => ⟨Static.bound v,v⟩,And.right⟩
    rw [eq];exact exists_bound _ fp
  · refine SAT.NPHard_language.of_reduction ⟨Release.encode,Release.emit,fun z => ?_⟩
    rw [local_iff]
    constructor
    · intro h
      obtain ⟨a,p,_⟩ := (Release.decision_slice z).1 h
      exact ⟨a,p⟩
    · rintro ⟨a,p⟩
      exact (Release.decision_slice z).2 a p

def pass (y a v : W) := Static.valid y a ∧
  (path y a v → fitsAt y a (initialWord a) v)

theorem test (y a v : W) :
    pass y a v ↔ Static.valid y a ∧ Board.off (Static.base y) (Static.main a) v := by
  apply and_congr_right
  intro s
  constructor
  · intro ok i j
    apply or_iff_not_imp_right.mpr
    intro n
    have p := not_not.mp n
    exact (position s i j p).mp
      (((join s (first s) ⟨i,j,p⟩).mp (ok ⟨i,j,p⟩)).symm.trans (init_phase _))
  · intro check vPath
    apply (join s (first s) vPath).mpr
    obtain ⟨i,j,p⟩ := vPath
    exact (init_phase _).trans ((position s _ _ p).mpr
      ((check i j).resolve_right (not_not.mpr p))).symm

def matrix : Language :=
  {t | pass (pairFst (pairFst t)) (pairSnd (pairFst t)) (pairSnd t)}

theorem public_eq : matrix=Static.check := by
  ext t
  exact test _ _ _

theorem public_P : matrix∈P := by rw [public_eq];exact Static.check_P

theorem two_blocks :
    closed=polyExistsLang Polynomial.X (polyForallLang (Polynomial.X+1) matrix) := by
  rw [public_eq,same_input,Static.named_eq]

theorem direct (y : W) :
    y∈closed ↔ ∃ a : W, a.length≤y.length ∧
      ∀ v : W, v.length≤y.length+1 → pass y a v := by
  constructor
  · rintro ⟨a,s,h⟩
    exact ⟨a,Static.bound s,fun v _ => ⟨s,h _ (first s) v⟩⟩
  · rintro ⟨a,_,ok⟩
    have s := (ok [] (Nat.zero_le _)).1
    refine ⟨a,(can_cut y a).1.mpr ⟨s,_,first s,fun v pathAt => ?_⟩⟩
    have cap : v.length≤y.length+1 := by
      obtain ⟨_,_,t,_⟩ := pathAt
      exact (SAT.ThreeSAT.witness_length_le _ _ t).trans (Nat.succ_le_succ (pairFst_length_le y))
    exact (ok v cap).2 pathAt

theorem conditional :
    (∃ choose∈FP, ∀ y∈closed, completeAt y (choose y)) ↔ P=NP := by
  constructor
  · rintro ⟨f,p,h⟩
    apply Static.selection.1.mp
    rw [← same_input]
    exact ⟨_,p,fun y v => (h y v).1⟩
  · intro eq
    obtain ⟨f,p,h⟩ := Static.choose_named eq
    refine ⟨f,p,fun y v => (named_at _ _).mpr (h _ ?_)⟩
    rwa [← same_input]

theorem single_np_target : (closed ≤ₚ localPair) ↔ NP=coNP := by
  constructor
  · exact fun h => (Static.collapse_iff complete).mp (h.mem_NP local_complete.1)
  · exact fun h => local_complete.2 _ ((Static.collapse_iff complete).mpr h)

end
end Elevator.Circuit
#print axioms Elevator.Circuit.local_complete
#print axioms Elevator.Circuit.two_blocks
#print axioms Elevator.Circuit.direct
#print axioms Elevator.Circuit.conditional
#print axioms Elevator.Circuit.single_np_target
