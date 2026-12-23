import ClockProjection

/-! Exact repair of the exchanged quantifiers. Preserve the entire
answer profile, commute the two operations, and keep only genuine
candidates. The only admissible subfamily is {h}. Classify which
single test can define that subfamily on all inputs. -/
namespace BarrierRoundTrip.Boundary
open Complexity
open Thread (candidate best)
open Stars (W)
open Shores (SAT3 repeated)
open scoped Classical
noncomputable section

def preserves (x : W) (R : Pool) :=
  ∀ a i, projection x R a i ↔ projection x all a i
def commutes (x : W) (R : Pool) :=
  ∀ a, localChange x R a ↔ globalChange x R a
def repair (x : W) (R : Pool) :=
  (∀ a, R a → candidate x a) ∧ preserves x R ∧ commutes x R

theorem enough {x h : W} (top : best x h) (R : Pool) :
    preserves x R ↔ R h := by
  constructor
  · intro p
    obtain ⟨b,_,c,t,le⟩ := (p h false).mpr
      ((envelope top _ _).mpr ⟨top.1.1,le_rfl⟩)
    have e : b=h := le_antisymm (top.2 _ c) ((rules (top.1.1.trans c.1.symm)).1.mp le)
    exact e ▸ t
  · intro keep a i
    constructor
    · rintro ⟨b,len,c,_,le⟩;exact ⟨b,len,c,trivial,le⟩
    · intro p
      obtain ⟨len,le⟩ := (envelope top _ _).mp p
      exact ⟨h,len,top.1,keep,le⟩

theorem unchanged {x : W} {R : Pool} (p : preserves x R) (a : W) :
    globalChange x R a ↔ best x a := by
  have eq : projection x R a=projection x all a := funext fun i => propext (p a i)
  rw [globalChange,eq]
  exact (interchanges x a).2.1

theorem unique_repair (x : W) (R : Pool) :
    repair x R ↔ ∀ a, R a ↔ best x a := by
  constructor
  · rintro ⟨valid,same,comm⟩ a
    have e := (before x R a).symm.trans ((comm a).trans (unchanged same a))
    exact ⟨fun h => e.mp ⟨valid a h,h⟩,fun h => (e.mpr h).2⟩
  · intro test
    obtain ⟨h,top,_⟩ := Thread.max_unique x
    have same := (enough top R).mpr ((test h).mpr top)
    have valid (a : W) (yes : R a) := ((test a).mp yes).1
    refine ⟨valid,same,fun a => ?_⟩
    rw [before,unchanged same,and_iff_right_of_imp (valid _),test]

/-- If no fibre is removed, the operations commute on the entire
input exactly when the original 3-SAT instance has no solution. -/
theorem all_iff (x : W) : commutes x all ↔ x ∉ SAT3 := by
  constructor
  · intro h sat
    exact (sample x).2.2.mpr sat (propext (h _))
  · intro no a
    apply iff_of_eq
    by_contra ne
    obtain ⟨b,ca,cb,lt⟩ := (conflict_iff x a).mp ne
    have only (t : W) (h : candidate x t) : t=repeated x false := by
      rcases h.2 with e|⟨_,cert⟩
      · exact e
      · exact (no ((SAT.ThreeSAT.mem_language_iff_witness x).mpr ⟨_,cert⟩)).elim
    rw [only a ca,only b cb] at lt
    exact (lt_irrefl _ lt)

/-- This language contains exactly the time boundary. -/
def peak : Language := {z | best (pairFst z) (pairSnd z)}
theorem co_complete : coNPComplete peak := by
  obtain ⟨g,fg,b⟩ := Thread.build
  have e : peak=Preset.alarmLang g := by
    ext z
    simp only [peak,Preset.alarmLang,Set.mem_ofPred_eq,
      (Preset.two_instants (b (pairFst z)) (pairSnd z)).1,Thread.marked]
    exact ((Thread.missing (b _) _).symm.trans decide_eq_true_iff.symm)
  rw [e];exact Preset.complete fg b

def gate (L : Language) := ∀ x, repair x (fun a => pair x a ∈ L)
def definable (C : Set Language) := ∃ L ∈ C, gate L

theorem gate_peak : gate peak := by
  intro x
  apply (unique_repair _ _).mpr
  intro a
  simp only [peak,Set.mem_ofPred_eq,pairFst_pair,pairSnd_pair]

theorem negative_test {L : Language} (p : gate L) (x : W) :
    pair x (repeated x false) ∈ L ↔ x ∉ SAT3 := by
  have e := (unique_repair _ _).mp (p x) (repeated x false)
  exact e.trans ((interchanges _ _).2.1.symm.trans (sample x).2.1)

theorem nondeterministic : definable NP ↔ NP = coNP := by
  constructor
  · rintro ⟨L,e,p⟩
    have fast := mem_FP_pair id_mem_FP (Shores.repeated_fp false)
    have eq : SAT3ᶜ = (fun x => pair x (repeated x false)) ⁻¹' L := by
      ext x;exact (negative_test p x).symm
    have hard : SAT3 ∈ coNP := mem_complClass.mpr
      (eq.symm ▸ mem_NP_preimage fast e)
    have completeSat : NPComplete SAT3 :=
      ⟨SAT.ThreeSAT.language_mem_NP,SAT.ThreeSAT.NPHard_language⟩
    exact completeSat.mem_coNP_iff_NP_eq_coNP.mp hard
  · intro e
    exact ⟨peak,e.symm ▸ co_complete.1,gate_peak⟩

theorem deterministic : definable P ↔ P = NP := by
  constructor
  · rintro ⟨L,e,p⟩
    have quick : FPPred (fun z => z ∈ L) := exists_decisionFn_of_mem_P e
    apply SAT.ThreeSAT.NPHard_language.P_eq_NP_of_mem_P
    apply FPPred.mem_P
    exact (quick.comp (mem_FP_pair id_mem_FP (Shores.repeated_fp false))).not.of_iff fun x =>
      (not_congr (negative_test p x)).trans not_not
  · intro h
    have toP : coNP = P := (NP_eq_coNP_of_P_eq_NP h).symm.trans h.symm
    exact ⟨peak,toP ▸ co_complete.1,gate_peak⟩

theorem levels :
    definable coNP ∧ (definable NP ↔ NP = coNP) ∧
    (definable P ↔ later ∈ P) ∧ (definable P ↔ Selector) :=
  ⟨⟨peak,co_complete.1,gate_peak⟩,nondeterministic,
    deterministic.trans fixed_language.symm,deterministic.trans selector_iff.symm⟩

end
end BarrierRoundTrip.Boundary
#print axioms BarrierRoundTrip.Boundary.enough
#print axioms BarrierRoundTrip.Boundary.unique_repair
#print axioms BarrierRoundTrip.Boundary.all_iff
#print axioms BarrierRoundTrip.Boundary.co_complete
#print axioms BarrierRoundTrip.Boundary.levels
