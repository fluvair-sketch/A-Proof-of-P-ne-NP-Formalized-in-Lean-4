import KnotEndpoint
import KnotControl

/-!
Remove the braid test entirely. Even an arbitrary uniform single
cycle on all candidates would already give collapse, because the
root has to move whenever a genuine positive candidate is present.
The permutation chosen independently for each source always exists.
-/
namespace KnotRoundTrip.OrbitTest
open Complexity Complexity.SAT BarrierRoundTrip
open VerifierLift.Loop
open Stars (W)
open Thread (candidate)
open scoped Classical
noncomputable section

def step (f : W → W) (x a : W) := f (pair x a)

def Cycle (t : W → W) (x : W) : Prop :=
  (∀ a, candidate x a → candidate x (t a)) ∧
  (∀ a b, candidate x a → candidate x b → t a=t b → a=b) ∧
   ∀ a, candidate x a → ∃ n : ℕ, t^[n] a=root x

theorem pointwise (x : W) : Cycle (perm x) x :=
  ⟨fun a h => (maps (match_perm x a)).mp h,fun _ _ _ _ e => (perm x).injective e,
    fun _ h => reaches_root h⟩

theorem fixed_root {x : W} {t : W → W} (h : Cycle t x) (fix : t (root x)=root x)
    (a : W) (good : candidate x a) : a=root x := by
  obtain ⟨n,hit⟩ := h.2.2 a good
  induction n generalizing a with
  | zero => exact hit
  | succ n ih =>
    rw [Function.iterate_succ_apply] at hit
    have eq := ih (t a) (h.1 _ good) hit
    exact h.2.1 a _ good (base x) (eq.trans fix.symm)

theorem readable {x : W} {t : W → W} (h : Cycle t x) :
    live x (t (root x)) ↔ x ∈ ThreeSAT.language := by
  rw [← exists_live]
  refine ⟨fun e => ⟨_,e⟩,?_⟩
  rintro ⟨w,a,b⟩
  exact ⟨h.1 _ (base _),fun fix => b (fixed_root h fix w a)⟩

def UniformCycle := ∃ f ∈ FP, ∀ x, Cycle (step f x) x

theorem uniform_iff_eq : UniformCycle ↔ P=NP := by
  constructor
  · rintro ⟨f,fp,cycle⟩
    apply ThreeSAT.NPHard_language.P_eq_NP_of_mem_P
    apply FPPred.mem_P
    have good : (fun x : W => step f x (root x)) ∈ FP :=
      mem_FP_comp (mem_FP_pair id_mem_FP (Shores.repeated_fp false)) fp
    exact (live_fp id_mem_FP good).of_iff (fun x => readable (cycle x))
  · intro eq
    obtain ⟨f,fp,_,_,ok⟩ := uniform_iff.mpr eq
    refine ⟨f,fp,fun x => ?_⟩
    rw [show step f x=perm x from funext fun a => (ok x a).1]
    exact pointwise x

theorem r1 : PNP.ArithmeticTransfer.SourceTransfer ↔ ¬UniformCycle :=
  Positive.Lap.r1_strength.trans (not_congr uniform_iff_eq.symm)

/-- The accepted language can always be copied with one empty
witness. This inclusion makes no assertion about internal labels. -/
def certificate (L : Language) (z w : W) := z∈L ∧ w=[]

theorem diagonal {L : Language} (p : L ∈ P) :
    L∈NP ∧ pairLang (certificate L) ∈ P ∧
    ∀ z, (∃! w, certificate L z w) ↔ z∈L := by
  have test : FPPred (fun z => z∈L) := exists_decisionFn_of_mem_P p
  refine ⟨P_subset_NP p,?_,fun z => ?_⟩
  · apply FPPred.mem_P
    apply ((test.comp pairFst_mem_FP).and
      (Board.eq_fp id_mem_FP (mem_FP_pair pairFst_mem_FP (constFn_mem_FP [])))).of_iff
    intro z
    constructor
    · rintro ⟨hit,e⟩
      exact ⟨pairFst z,[],e,hit,rfl⟩
    · rintro ⟨a,b,rfl,h,rfl⟩
      rw [pairFst_pair]
      exact ⟨h,rfl⟩
  · exact ⟨fun h => h.exists.choose_spec.1,fun h => ⟨[],⟨h,rfl⟩,fun _ u => u.2⟩⟩

end
end KnotRoundTrip.OrbitTest
