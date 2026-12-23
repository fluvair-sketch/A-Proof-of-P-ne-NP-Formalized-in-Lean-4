import FiberVisibility

/-! Seeing WHICH side of a supplied address is being observed is
easier than knowing WHICH address is the hole. The former is a single
fixed-level test, with no collapse assumption. -/
namespace BarrierRoundTrip.Thread
open Complexity SecondExchange FixedTests
open Stars (W)
open Shores (span repeated SAT3 side)
open PNP.TriangleSimulation (signature signature_refines)
open scoped Classical
noncomputable section

theorem orientation_visible :
    ∃ K, ∀ k ≥ K, ∀ (y a : W), Stars.vertex y a → 0 < a.length →
      reports k y a ≠ reports k y (flip a) := by
  have read := Shores.side_fp (mem_FP_comp load_fp pairSnd_mem_FP)
  let L : Language := {t | side (pairSnd (load t))=true}
  obtain ⟨K,cap⟩ := (test_iff L).mp (FPPred.mem_P read)
  refine ⟨K,fun k ge y a valid positive eq => ?_⟩
  have other : Stars.vertex y (flip a) := by
    rw [Stars.vertex,len_flip];exact valid
  let wireAt := fun b => wire (packed (Static.base y)) (Static.main b none)
  have same : signature k (wireAt a) = signature k (wireAt (flip a)) :=
    congrArg (fun t : Summary => t.1.1 none) eq
  have wrong : wireAt a ∈ L ↔ wireAt (flip a) ∈ L :=
    decide_eq_decide.mp ((cap.mono ge).constant_on_types same)
  simp only [L,Set.mem_ofPred_eq,wireAt,restore valid,restore other,pairSnd_pair,
    side_flip positive] at wrong
  cases e : side a <;> simp [e] at wrong

def BudgetAt (g : W → W) (k b : ℕ) :=
  ∃ D : Summary → Bool, ∀ x,
    let d := fun a => D (reports k (g x) a)
    retained x d ∧ cost x (g x) d ≤ b

theorem low {x y : W} (h : Strong x y) (D : Summary → Bool) :
    let d := fun a => D (reports 2 y a)
    ¬single x d ∧ (retained x d → 2^(x.length+4) ≤ cost x y d + 2) := by
  let d := fun a => D (reports 2 y a)
  have stable : ConstantOn 2 x y d := by
    intro a _ b _ e
    exact congrArg (fun v => D v.2) e
  exact ⟨no_single h d stable,forced_price h d stable⟩

theorem ordinary {g : W → W} (fp : g ∈ FP) {k b : ℕ} (yes : BudgetAt g k b) :
    NonemptyBudget g b := by
  obtain ⟨D,h⟩ := yes
  exact ⟨fun x a => D (reports k (g x) a),
    readable k D (mem_FP_comp pairFst_mem_FP fp) pairSnd_mem_FP,h⟩

theorem fixed_level {g : W → W} (fp : g ∈ FP) (ok : ∀ x, Built x (g x)) :
    (∃ k, BudgetAt g k 2) ↔ P = NP := by
  constructor
  · rintro ⟨_,h⟩
    exact force ok (by decide : 2<4) (ordinary fp h)
  · intro eq
    obtain ⟨k,D,read⟩ := exact_if eq
    refine ⟨k,D,fun x => ?_⟩
    let d := fun a => D (reports k (g x) a)
    have same (a : W) (p : a ∈ ports x) : d a = marked (g x) a :=
      read _ _ (((ok x).2.1 _).mpr (allowed.mp p))
    obtain ⟨a,u,_⟩ := unique (ok x)
    have port := allowed.mpr (((ok x).2.1 a).mp u.1)
    refine ⟨⟨a,port,(same a port).trans (decide_eq_true u)⟩,le_of_eq ?_⟩
    apply (minimum_iff (ok x) d).mpr
    intro z p yes
    have hole : Shores.hole (g x) z := of_decide_eq_true ((same z p).symm.trans yes)
    exact (endpoints (ok x) hole _).mpr (Or.inl rfl)

def probes (g : W → W) (k : ℕ) (x : W) :=
  (reports k (g x) (repeated x false),reports k (g x) (flip (repeated x false)))

private theorem covered {g a : W → W} (k : ℕ) (hg : g ∈ FP) (ha : a ∈ FP) :
    Absorbed (fun x => reports k (g x) (a x)) :=
  together (sees k PanelFormula.candidate hg ha) (sees k Pinned.alternate hg ha)

/-- A cross-input collision, on two explicitly named probes per input.
It must not be confused with a comparison of h and flip h on one input. -/
theorem collision {g : W → W} (fp : g ∈ FP) (ok : ∀ x, Built x (g x)) :
    (∀ k, ∃ x z, x ∈ SAT3 ∧ z ∉ SAT3 ∧ probes g k x = probes g k z) ↔ P ≠ NP := by
  constructor
  · intro all eq
    obtain ⟨k,D,read⟩ := exact_if eq
    have flag (x) :
        D (probes g k x).1 ≠ D (probes g k x).2 ↔ x ∉ SAT3 := by
      have l : Stars.vertex (g x) (repeated x false) := ((ok x).2.1 _).mpr List.length_replicate
      have r : Stars.vertex (g x) (flip (repeated x false)) :=
        ((ok x).2.1 _).mpr ((len_flip _).trans List.length_replicate)
      simp only [probes,read _ _ l,read _ _ r]
      exact zero_iff (ok x)
    obtain ⟨x,z,yes,no,same⟩ := all k
    apply (flag x).mp _ yes
    rw [same]
    exact (flag z).mpr no
  · intro ne k
    by_contra fail
    have left := covered k fp (Shores.repeated_fp false)
    have right := covered k fp (mem_FP_comp (Shores.repeated_fp false) public_flip)
    have both : Absorbed (probes g k) := together left right
    obtain ⟨m,cap⟩ := both
    let accept := fun u => ∃ x ∈ SAT3, signature m x = u
    apply ne
    apply SAT.ThreeSAT.NPHard_language.P_eq_NP_of_mem_P
    apply FPPred.mem_P
    apply (FixedTests.read m accept).of_iff
    intro z
    constructor
    · rintro ⟨x,yes,same⟩
      exact Classical.byContradiction fun no => fail ⟨x,z,yes,no,cap _ _ same⟩
    · exact fun h => ⟨z,h,rfl⟩

end
end BarrierRoundTrip.Thread
#print axioms BarrierRoundTrip.Thread.orientation_visible
#print axioms BarrierRoundTrip.Thread.low
#print axioms BarrierRoundTrip.Thread.fixed_level
#print axioms BarrierRoundTrip.Thread.collision
