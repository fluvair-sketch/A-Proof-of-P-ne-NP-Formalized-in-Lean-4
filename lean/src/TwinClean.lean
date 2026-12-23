import TwinRegular
import TwinRelative

/-! A normalization at the middle that does not use a SAT answer.
Remove the dummy ticket when the empty word already verifies.
The two positive prices then obey an exact affine relation. -/
namespace KnotRoundTrip.Next.Twin
open Complexity Complexity.SAT BarrierRoundTrip Finset
open Stars (W)
open Thread (Public Built)
open Register (origin Gate)
open scoped Classical
noncomputable section
variable {g : W → W} {D : Gate} {m a : W}

def known (m : W) := ThreeSAT.Witness (centre m) []
def remove (F : Gate) : Gate := fun m a =>
  downward F m a && !(decide (known m ∧ a = origin (centre m)))
def cleanTable (F : Gate) : Gate := upward (remove F)
def factorCount (F : Gate) (m : W) :=
  num (fun _ => remove F m) m

theorem known_fp : FPPred known := by
  have t : FPPred (fun z => z∈pairLang ThreeSAT.Witness) :=
    exists_decisionFn_of_mem_P ThreeSAT.pairLang_witness_mem_P
  exact (t.comp (mem_FP_pair centre_fp (constFn_mem_FP []))).of_iff
    fun z => mem_pairLang_pair _ _ _

theorem public_clean (p : Public D) : Public (cleanTable D) := by
  apply public_up
  have r := (known_fp.comp pairFst_mem_FP).and
    (Board.eq_fp pairSnd_mem_FP (mem_FP_comp (mem_FP_comp pairFst_mem_FP centre_fp)
      (Shores.repeated_fp false)))
  exact ((public_down p).and r.not).of_iff fun z => by
    simp only [remove,origin,Function.comp_apply,Bool.and_eq_true,Bool.not_eq_true']
    exact and_congr_right (fun _ => ⟨fun u => decide_eq_false u, fun v => of_decide_eq_false v⟩)

theorem sound_clean (b : ∀ x, Built x (g x)) (s : Center.safe g paths D) :
    Center.safe g paths (cleanTable D) := by
  apply safe_up b
  intro m a h
  have t := (safe_pull b).mp s m a h
  have n : ¬ (known m ∧ a = origin (centre m)) := fun c =>
    (canonical h ((ThreeSAT.mem_language_iff_witness _).mpr ⟨_,c.1⟩)).1 c.2
  simp [remove,n,t]

theorem subset (D : Gate) (m : W) : sub (cleanTable D m) (D m) := by
  have std : standard m (remove D m) := by
    intro a e
    have t := (Bool.and_eq_true_iff.mp e).1
    exact pull_standard _ _ _ t
  exact (adjoint std _).mpr (fun _ e => (Bool.and_eq_true_iff.mp e).1)

theorem cheaper (b : ∀ x, Built x (g x)) (s : Center.safe g paths D) (m : W) (i : Bool) :
    let x := text m i
    Center.cost g (cleanTable D) m x≤Center.cost g D m x ∧
    Center.observed g (cleanTable D) m x≤Center.observed g D m x := by
  let x := text m i
  have p := subset D m
  have q := Center.charge b s (arm m i)
  have r := Center.charge b (sound_clean b s) (arm m i)
  have sub1 : Thread.marks x (cleanTable D m)⊆Thread.marks x (D m) := by
    intro a h
    obtain ⟨l,u⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨l,p a u⟩
  have sub2 : Reverse.firstSet (Center.atCenter (cleanTable D) m) x⊆
      Reverse.firstSet (Center.atCenter D m) x := by
    intro a h
    obtain ⟨l,u⟩ := Reverse.first_mem.mp h
    exact Reverse.first_mem.mpr ⟨p a l,u⟩
  have a := card_le_card sub1
  have c := card_le_card sub2
  unfold x at a c
  dsimp only;omega

theorem twice (b : ∀ x, Built x (g x)) (s : Center.safe g paths D) (v : known m) :
    let L := Center.observed g (cleanTable D) m (text m false)
    let R := price g (cleanTable D) m
    let t := factorCount D m
    1≤t ∧ L+1=2*t ∧ R+1=4*t ∧ R=2*L+1 ∧ (5≤R ↔ 7≤R) ∧
    excess (cleanTable D) m=2*(t-1) := by
  have yes := (middle_sat _).mp ((ThreeSAT.mem_language_iff_witness _).mpr ⟨[],v⟩)
  let H : Gate := fun _ => remove D m
  have zero : fallback H m=0 := by simp [fallback,H,remove,v]
  have L := (Center.charge b (sound_clean b s) (arm m false)).2
  have R := (Center.charge b (sound_clean b s) (arm m true)).2
  have eq (i : Bool) :
      Reverse.firstSet (Center.atCenter (cleanTable D) m) (text m i)=
        Reverse.firstSet (Center.atCenter (joint H) m) (text m i) := rfl
  rw [eq,(counts H m).1,zero,zero_add] at L
  rw [eq,(counts H m).2,zero,zero_add] at R
  have old := (numbers b (sound_clean b s) yes).2.2
  change price g (cleanTable D) m+1=2*(2*num H m) at R
  change 1≤num H m ∧ _=2*num H m ∧ _=4*num H m ∧ _ ∧ _ ∧
    excess (cleanTable D) m=2*(num H m-1)
  omega

theorem applies (z : W) : known (Guard.word z) := by
  obtain ⟨φ,e,h,_⟩ := from_empty (Guard.empty z)
  have eq : centre (Guard.word z)=Guard.word z := (direct e h).trans e.symm
  rw [known,eq];exact Guard.empty z
end
end KnotRoundTrip.Next.Twin
