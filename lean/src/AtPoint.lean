import JointLimit
import Exchange
import Seed

/-! # Keep a single named point through all stages of the construction -/
namespace AtPoint
open LivePairs OnePoint UniversalDirection JointLimit PNP Filter Topology

/-- The joint distribution of the two endpoints, localized to the given point. -/
structure Centered (D : Set Pair) (z : Point) (U : Ultrafilter Pair) : Prop where
  legal : D ∈ U
  left : Tendsto (fun p => profile p.1) (U : Filter Pair) (𝓝 z)
  right : Tendsto (fun p => profile p.2) (U : Filter Pair) (𝓝 z)

/-- Contact at this very point is equivalent to a *single coupled* limit.
Every finite approximation remains in D, with both coordinates chosen together. -/
theorem fixed_center (D : Set Pair) (z : Point) :
    (z,z) ∈ closure (both '' D) ↔ ∃ U, Centered D z U := by
  constructor
  · intro h
    let tube (k : ℕ) := {w : Point | ∀ i ≤ k, w i = z i}
    have op (k : ℕ) : IsOpen (tube k) := by
      have e : tube k = ⋂ i ∈ Finset.range (k+1), {w : Point | w i = z i} := by
        ext w
        simp only [tube,Set.mem_ofPred_eq,Set.mem_iInter,Finset.mem_range,Nat.lt_succ_iff]
      rw [e]
      refine isOpen_biInter_finset fun i _ => ?_
      have ev : Continuous (fun w : Point => w i) := continuous_apply i
      exact (isOpen_discrete ({z i} : Set ℕ)).preimage ev
    have step (k : ℕ) : ∃ p ∈ D, both p ∈ (tube k ×ˢ tube k) := by
      have inz : z ∈ tube k := fun _ _ => rfl
      obtain ⟨_,htr,p,hp,rfl⟩ := mem_closure_iff.mp h _ ((op k).prod (op k)) ⟨inz,inz⟩
      exact ⟨p,hp,htr⟩
    choose p hp how using step
    obtain ⟨U,hU⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
    refine ⟨U.map p,⟨?_,?_,?_⟩⟩
    · change ∀ᶠ i in (U : Filter ℕ), p i ∈ D
      exact Eventually.of_forall hp
    · apply tendsto_pi_nhds.mpr
      intro k
      apply tendsto_nhds_of_eventually_eq
      change ∀ᶠ i in (U : Filter ℕ), profile (p i).1 k = z k
      exact ((eventually_ge_atTop k).filter_mono hU).mono fun i hi => (how i).1 _ hi
    · apply tendsto_pi_nhds.mpr
      intro k
      apply tendsto_nhds_of_eventually_eq
      change ∀ᶠ i in (U : Filter ℕ), profile (p i).2 k = z k
      exact ((eventually_ge_atTop k).filter_mono hU).mono fun i hi => (how i).2 _ hi
  · rintro ⟨U,h⟩
    refine mem_closure_of_tendsto (h.left.prodMk_nhds h.right) ?_
    have mem : ∀ᶠ p in (U : Filter Pair), p ∈ D := h.legal
    exact mem.mono fun p hp => ⟨p,hp,rfl⟩

theorem to_paired {D : Set Pair} {z : Point} {U : Ultrafilter Pair}
    (sound : ∀ p ∈ D, opp p) (c : Centered D z U) : Paired U := by
  have mem : ∀ᶠ p in (U : Filter Pair), p ∈ D := c.legal
  refine ⟨mem.mono sound,fun k => ?_⟩
  have hood : {z k} ∈ 𝓝 (z k) := isOpen_discrete _ |>.mem_nhds (Set.mem_singleton _)
  have h₁ : ∀ᶠ p in (U : Filter Pair), profile p.1 k = z k := (c.left.apply_nhds k) hood
  have h₂ : ∀ᶠ p in (U : Filter Pair), profile p.2 k = z k := (c.right.apply_nhds k) hood
  exact (h₁.and h₂).mono fun p hp => (entry_eq k _ _).mp (hp.1.trans hp.2.symm)

theorem one_point_direction {D : Set Pair} (sound : ∀ p ∈ D, opp p) {z : Point}
    (h : (z,z) ∈ closure (both '' D)) :
    ∃ U, Centered D z U ∧ gap (OneDirection.delta U) ∧
      ∀ r : Transfer.Reader, OneDirection.delta U (truth - answer r) = 1 := by
  obtain ⟨U,c⟩ := (fixed_center D z).mp h
  have g := direction_of_pair (to_paired sound c)
  exact ⟨U,c,g,errors g⟩

/-- Every finite collection of real queries can be matched exactly by one
finite-level decoder; finite rows can never support the universal functional. -/
theorem interpolate (s : Finset Query) :
    ∃ f : Query → F, Sees f ∧ ∀ q ∈ s, f q = truth q := by
  classical
  obtain ⟨k,sep⟩ := FiniteSplit.isolate_finset s
  let d (t : List ℕ) : F := if ∃ q ∈ s, view k q = t ∧ yes q then 1 else 0
  refine ⟨fun q => d (view k q),⟨k,d,fun _ => rfl⟩,?_⟩
  intro q hq
  have eq : (∃ x ∈ s, view k x = view k q ∧ yes x) ↔ yes q := by
    refine ⟨?_,fun y => ⟨q,hq,rfl,y⟩⟩
    rintro ⟨x,_,e,y⟩
    exact (sep q hq x e) ▸ y
  simp only [d,eq,truth]

theorem no_finite_support {L : Dual} (g : gap L) (s : Finset Query) :
    ¬ ∀ f h : Query → F, (∀ q ∈ s, f q = h q) → L f = L h := by
  intro finiteRead
  obtain ⟨f,hf,onS⟩ := interpolate s
  exact zero_ne_one (((g.2 _ hf).symm.trans (finiteRead f truth onS)).trans g.1)
end AtPoint
