import RFinal
import PinnedCheck

/-! The original eight-bit panel. The two native queries differ at
one specified site, the seventh bit of the two prefixes. The first
prefix is a certified solution on every target formula, even when
the source is unsatisfiable. -/
namespace KnotRoundTrip.Next.Panel
open Complexity Complexity.SAT PNP BarrierRoundTrip
open PNP.TriangleSimulation (Probe radius)
open Pinned (easy instanceWord)
open Edge (W)
open scoped Classical
noncomputable section

def hard := PanelFormula.candidate Pinned.switch
def tape (z a : W) := pair (instanceWord z) a
def accepts (c : Probe) (z : W) := c.answer (tape z hard)=1
def truth (z : W) := Pinned.value (Pinned.input z)
def excess (c : Probe) (z : W) : ℕ := if accepts c z then 0 else 1

theorem controls (z : W) :
    ThreeSAT.Witness (instanceWord z) easy ∧
    (PrefixLanguage.Live (instanceWord z) hard ↔ z∈SAT.language) ∧
    Pinned.promise (Pinned.input z) ∧
    (truth z=if z∈SAT.language then 0 else 1) := by
  obtain ⟨q,_,v⟩ := Pinned.reduction z
  refine ⟨?_,?_,q,v⟩
  · obtain ⟨φ,e,s⟩ := Lift.canonical z
    rw [Pinned.instance_eq e];exact Pinned.constant_ok _ s
  obtain ⟨φ,e,s⟩ := Lift.canonical z
  have a : z∈SAT.language ↔ ThreeSAT.reduction z∈ThreeSAT.language :=
    ThreeSAT.mem_language_iff_reduction_mem z
  rw [e,ThreeSAT.encode_mem_language_iff,and_iff_right s] at a
  rw [Pinned.instance_eq e,hard,Pinned.live_main _ s _,a]
  simp only [show Pinned.switch≠Weave.OddCube.origin by decide,false_or,
    true_and]

theorem geometry (z : W) :
    (tape z hard).length=(tape z easy).length ∧
    Edge.adjacent (tape z hard) (tape z easy) (2*(instanceWord z).length+8) ∧
    LivePairs.view 2 (instanceWord z,hard)=LivePairs.view 2 (instanceWord z,easy) ∧
    (∀ d, radius d (tape z hard)=radius d (tape z easy)) := by
  have e : (tape z hard).length=(tape z easy).length := by
    rw [tape,tape,pair_length,pair_length];rfl
  refine ⟨e,?_,PanelFormula.match2_any _ _ _,fun d => by rw [radius,radius,e]⟩
  let a : W := [true,false,true,false,false,false]
  refine ⟨delimit (instanceWord z)++a,[false],false,?_,?_,?_⟩
  · rw [List.length_append,delimit_length,show a.length=6 from rfl]
  · rw [List.append_assoc];rfl
  rw [List.append_assoc];rfl

/-- This is deliberately weaker than correctness on all extensions.
Only one compulsory positive and one safe answer are required. -/
structure Honest (c : Probe) : Prop where
  clock : 0<c.degree
  compulsory : ∀ z, c.answer (tape z easy)=1
  safe : ∀ z, accepts c z → z∈SAT.language

variable {c : Probe}
theorem routine (g : Honest c) : FPPred (accepts c) :=
  (RollProbe.probe c g.clock (fun i => i=1)).comp (mem_FP_pair Pinned.instance_fp (constFn_mem_FP hard))

theorem precise (h : P=NP) :
    ∃ c, Honest c ∧ ∀ z, accepts c z ↔ z∈SAT.language := by
  have p : PrefixLanguage.language∈P := by rw [h];exact PrefixLanguage.mem_NP
  obtain ⟨c,d,a⟩ := VerifierLift.Single.engine p
  have read (z v : W) : c.answer (tape z v)=1 ↔ PrefixLanguage.Live (instanceWord z) v := by
    rw [a]
    simp [tape,PrefixLanguage.language]
  have eq z := (read z hard).trans (controls z).2.1
  exact ⟨c,⟨d,fun z => (read z _).mpr ⟨_,(controls z).1,List.prefix_rfl⟩,
    fun z => (eq z).mp⟩,eq⟩

theorem raw (c : Probe) (g : Honest c) (n : ℕ) (z : W) :
    Universal.Hide.Protected n c (tape z hard) (tape z easy) ↔ ¬accepts c z := by
  rw [Universal.Hide.same _ _ _ _ (geometry z).1,Universal.Link.invariant,Universal.Link.invariant,
    ite_eq_left (g.compulsory _),and_iff_left rfl]
  unfold accepts
  split
  · next e => exact iff_of_false (by decide +kernel) (not_not.mpr e)
  · next e => exact iff_of_true rfl e

theorem physical_for_everyone (c : Probe) (g : Honest c) {z : W} (no : z∉SAT.language)
    (n : ℕ) :
    truth z=1 ∧ Universal.Hide.Protected n c (tape z hard) (tape z easy) := by
  rw [(controls z).2.2.2,ite_eq_right no]
  exact ⟨rfl,(raw c g n z).mpr (mt (g.safe _) no)⟩

theorem correction (g : Honest c) (z : W) :
    (truth z).toNat≤excess c z ∧
      (excess c z-(truth z).toNat=1 ↔ z∈SAT.language ∧ ¬accepts c z) := by
  rw [(controls z).2.2.2]
  by_cases v : z∈SAT.language
  · by_cases e : accepts c z <;> simp [excess,e,v]
  simp [excess,v,mt (g.safe _) v]

end
end KnotRoundTrip.Next.Panel
