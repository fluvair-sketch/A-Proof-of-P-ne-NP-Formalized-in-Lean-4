import ThreeWay
import SpectralLaw

/-!
# Separating the exact law, a working mechanism, and the full-level barrier

The actual transported pair supplies the common point whenever the complete
levels grow. No promise is made that the point is a finite input, that the
whole trajectory converges, or that a common P-time successor can exist.
-/
namespace LawEndpoint
open LivePairs LiveFork PNP DescentLaw LevelLaw ReplayBarrier FixedTests
open Filter Topology OnePoint JointLimit
open PNP.PrefixLanguage (Word)
open scoped Classical
noncomputable section

/-- Ordinary FP absorption has a free input resolution. The desired law,
in contrast, prescribes the old resolution ahead of time. -/
theorem ordinary (E : Query → Query) (f : Word → Word) (hf : f ∈ Complexity.FP)
    (wire : ∀ q, packed (E q) = f (packed q)) (l : ℕ) :
    ∃ m, Descends Set.univ (view m) (view l ∘ E) := by
  obtain ⟨m,e⟩ := query_modulus E hf wire l
  exact ⟨m,fun x _ y _ => e x y⟩

/-- Factorization is local. The fresh report does not have to be
computable from the old report outside the stated domain. -/
theorem exact_step {Y Z : Type} [Nonempty Z] (S : Set Query) (W : Query → Y)
    (V : Query → Z) (E : Query → Query) : Law S W V E ↔
      (∃ D : Y → Z, ∀ x ∈ S, V (E x) = D (W x)) ∧ Payload S E := by
  constructor
  · exact fun h => ⟨h.read,h.keeps⟩
  · exact fun h => ⟨(factor_iff _ _ _).mpr h.1,h.2⟩

/-- Exact certificate transport implies preservation of all four child
patterns; the zero test of the parent is not silently identified with a child. -/
theorem from_certificates {Y Z : Type} (S : Set Query) (W : Query → Y)
    (V : Query → Z) (E : Query → Query) (D : Y → Z)
    (wire : ∀ q ∈ S, V (E q) = D (W q))
    (cert : ∀ q ∈ S, Nonempty (TransportCert.Bridge q (E q))) :
    Law S W V E ∧ ∀ q ∈ S, ∀ state, TransportCert.HasState (E q) state ↔ TransportCert.HasState q state := by
  constructor
  · refine ⟨fun x hx y hy e => (wire x hx).trans ((congrArg D e).trans (wire y hy).symm),?_⟩
    intro q h b force
    obtain ⟨T⟩ := cert q h
    exact T.forced force
  · intro q h
    obtain ⟨T⟩ := cert q h
    exact T.state

/-- One point supported in the joint closure of EVERY tail of the actual
trajectory, rather than an unrelated family of reconstructed examples. -/
theorem tails (M : Wheel) : ∃ (x y : Query) (z : Point),
    (∀ i, Forced (M.run x i) false ∧ Forced (M.run y i) true) ∧ Switch z ∧
    ∀ n : ℕ, (z,z) ∈ closure (both '' {p | ∃ i ≥ n, p = (M.run x i,M.run y i)}) := by
  obtain ⟨x,y,st⟩ := M.two
  let a := fun i => M.run x i
  let b := fun i => M.run y i
  obtain ⟨U,hU⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  have stable (k : ℕ) : ∃ z ∈ Set.range (entry k), ∀ᶠ i in U, profile (a i) k = z := by
    apply (Ultrafilter.eventually_exists_mem_iff (f:=U)
      (P:=fun z i => profile (a i) k = z) (OnePoint.finite k)).mp
    exact Eventually.of_forall fun i => ⟨_,⟨a i,rfl⟩,rfl⟩
  choose z _ hz using stable
  have tx : Tendsto (fun i => profile (a i)) U (𝓝 z) :=
    tendsto_pi_nhds.mpr fun k => tendsto_nhds_of_eventually_eq (hz k)
  have ty : Tendsto (fun i => profile (b i)) U (𝓝 z) := by
    refine tendsto_pi_nhds.mpr fun k => (tx.apply_nhds k).congr' ?_
    refine ((eventually_ge_atTop k).filter_mono hU).mono fun i le => ?_
    exact (entry_eq k (a i) (b i)).mpr (lower (le.trans (Nat.le_add_left _ _)) (st i).2.2)
  refine ⟨x,y,z,fun i => ⟨(st i).1,(st i).2.1⟩,⟨?_,?_⟩,?_⟩
  · exact mem_closure_of_tendsto tx (Eventually.of_forall fun i => ⟨a i,(st i).1,rfl⟩)
  · exact mem_closure_of_tendsto ty (Eventually.of_forall fun i => ⟨b i,(st i).2.1,rfl⟩)
  · intro n
    refine mem_closure_of_tendsto (tx.prodMk_nhds ty) ?_
    exact ((eventually_ge_atTop n).filter_mono hU).mono (fun i hi => ⟨(a i,b i),⟨i,hi,rfl⟩,rfl⟩)

/-- Explicit positive and negative parts of the checked result. -/
theorem result :
    (∀ i, Law (Gear.sample i) (Gear.report i) (Gear.report (i+1)) Gear.expand ∧
      Set.InjOn Gear.expand (Gear.sample i) ∧ Clash (Gear.sample i) (Gear.report i)) ∧
    (∀ i : ℕ, Clash (Braided.space (3^i)) (Braided.name (3^i))) ∧
    (ArithmeticTransfer.SourceTransfer ↔ Nonempty Wheel) ∧
    (∀ M : Wheel, ¬ Uniform M) :=
  ⟨fun i => ⟨Gear.law i,Gear.injective i,(WorkingWheel.nontrivial i).1⟩,
    ThreeWay.recurrent,LevelLaw.iff_wheel,not_uniform⟩
end
end LawEndpoint
