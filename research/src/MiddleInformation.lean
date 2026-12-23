import MiddleCriterion

/-!
What must a reusable compressed board retain? Two isolated requests
test the two independent components. A decoder restricted to the
middle can obtain neither extra power nor extra information by
materializing and rereading a fresh expansion.
-/
namespace Elevator.Middle
open Complexity Complexity.SAT
open scoped Classical
noncomputable section

def probe (b : Bool) := jobs true [b] [b]

theorem inspect (m : State) (b : Bool) :
    asks (board m (probe b)) ↔ allow m b=true := by
  have law (t : Bool) : request [b] [b] 0 ≠ lost t ↔ t=b := by
    cases t <;> cases b <;> decide
  rw [show board m (probe b)=question m true [b] [b] from rfl,shared]
  constructor
  · rintro ⟨t,p,h⟩
    have eq := (law t).mp (h 0 (by simp))
    exact eq ▸ p
  · intro h
    refine ⟨b,h,fun i hi => ?_⟩
    rw [show i=0 by simpa using hi]
    exact (law b).mpr rfl

variable {M : Type}
def sufficient (C : W → M) :=
  ∃ decideFrom : M → W → Prop, ∀ q t, decideFrom (C q) t ↔ pair q t∈source

theorem factors (C : W → M) :
    sufficient C ↔ ∀ q r, C q=C r → possibilities q=possibilities r := by
  constructor
  · rintro ⟨d,h⟩ q r same
    have bit (b : Bool) : allow (possibilities q) b=allow (possibilities r) b := by
      have see (u : W) : d (C u) (probe b) ↔ allow (possibilities u) b=true := by
        rw [h]
        change asks (compress (pair u (probe b))) ↔ _
        rw [no_reread,inspect]
      apply Bool.eq_iff_iff.mpr
      rw [← see,← see,same]
    exact Prod.ext (bit false) (bit true)
  · intro h
    refine ⟨fun m t => ∃ r, C r=m ∧ asks (board (possibilities r) t),fun q t => ?_⟩
    change _ ↔ asks (compress (pair q t))
    rw [no_reread]
    exact ⟨fun ⟨r,e,p⟩ => h r q e ▸ p,fun a => ⟨q,rfl,a⟩⟩

theorem states [Fintype M] {C : W → M} (good : sufficient C) : 4 ≤ Fintype.card M := by
  have inject : Function.Injective (fun m : State => C (old m)) := by
    intro m n e
    exact (realize m).symm.trans (((factors _).mp good _ _ e).trans (realize n))
  simpa [State] using Fintype.card_le_of_injective _ inject

theorem attained : sufficient possibilities ∧ Fintype.card State=4 :=
  ⟨(factors _).mpr (fun _ _ e => e),by simp [State]⟩

/-- A polynomial decoder on a compressed public board suffices to
recover its two-bit branch table, using the board alone. -/
def publiclySolves (C : W → W) :=
  ∃ D : Language, D∈P ∧ ∀ q t, pair (C q) t∈D ↔ pair q t∈source

theorem recover {C : W → W} (good : publiclySolves C) :
    ∃ r∈FP, ∀ q, r (C q)=wire (possibilities q) := by
  obtain ⟨D,e,p⟩ := good
  have test : FPPred (fun z => z∈D) := exists_decisionFn_of_mem_P e
  let a (b : Bool) (z : W) := pair z (probe b)∈D
  have bit (b : Bool) : FPPred (a b) := test.comp (mem_FP_pair id_mem_FP (constFn_mem_FP _))
  have reply (q : W) (b : Bool) : decide (a b (C q))=allow (possibilities q) b := by
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    unfold a
    rw [p]
    change asks (compress (pair q (probe b))) ↔ _
    rw [no_reread,inspect]
  refine ⟨_,Cobham.appendFn_mem_FP (bit false).flag_mem_FP (bit true).flag_mem_FP,fun q => ?_⟩
  change [decide (a false (C q)),decide (a true (C q))]=_
  rw [reply,reply];rfl

theorem materialize {C : W → W} (good : publiclySolves C) :
    ∃ g∈FP, ∀ q t, g (pair (C q) t)=(expand (compress (pair q t))).encode := by
  obtain ⟨r,h,e⟩ := recover good
  have assemble := mem_FP_pair (mem_FP_comp pairFst_mem_FP h) pairSnd_mem_FP
  refine ⟨_,mem_FP_comp assemble generate,fun q t => ?_⟩
  simp only [Function.comp_apply,pairFst_pair,pairSnd_pair,e,no_reread,board]

theorem public_iff {C : W → W} :
    publiclySolves C ↔ ∃ r∈FP, ∀ q, r (C q)=wire (possibilities q) := by
  refine ⟨recover,?_⟩
  rintro ⟨r,h,e⟩
  let f := fun z => pair (r (pairFst z)) (pairSnd z)
  have pre := mem_FP_pair (mem_FP_comp pairFst_mem_FP h) pairSnd_mem_FP
  refine ⟨{z | asks (f z)},FPPred.mem_P (test_fp.comp pre),fun q t => ?_⟩
  change asks (f (pair (C q) t)) ↔ asks (compress (pair q t))
  simp only [f,pairFst_pair,pairSnd_pair,e,no_reread,board]

end
end Elevator.Middle
#print axioms Elevator.Middle.factors
#print axioms Elevator.Middle.states
#print axioms Elevator.Middle.attained
#print axioms Elevator.Middle.materialize
#print axioms Elevator.Middle.public_iff
