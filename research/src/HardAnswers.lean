import Follow

/-!
# Failure of fixed witness programs near two kinds of boundary

Success is itself a polynomial-time test. At a switch both representatives
are live, but success would also reveal their incompatible next bits.
-/

namespace HardAnswers

open PNP LivePairs FixedTests LiveFork OnePoint
open Filter Topology
open scoped Classical

private theorem transfers {L : Complexity.Language} (hL : L ∈ Complexity.P) :
    ∃ K, ∀ k ≥ K, ∀ x y : Query, profile x k = profile y k →
      (packed x ∈ L ↔ packed y ∈ L) := by
  obtain ⟨K, cap⟩ := (test_iff _).mp hL
  refine ⟨K, ?_⟩
  intro k le x y e
  have h := (cap.mono le).constant_on_types (u := packed x) (v := packed y)
    ((entry_eq k x y).mp e)
  simpa only [decide_eq_decide] using h

private theorem packed_injective : Function.Injective packed := by
  intro x y e
  apply Prod.ext
  · simpa only [packed, Complexity.pairFst_pair] using congrArg Complexity.pairFst e
  · simpa only [packed, Complexity.pairSnd_pair] using congrArg Complexity.pairSnd e

private def nextBit (f : List Bool → List Bool) : Complexity.Language :=
  {w | (f w)[(Complexity.pairSnd w).length]?.getD false = true}

private theorem reads_forced {f : List Bool → List Bool} {q : Query} {b : Bool}
    (h : Forced q b) (hit : Follow.Ext q (f (packed q))) :
    packed q ∈ nextBit f ↔ b = true := by
  obtain ⟨t, ht⟩ := all_extensions h _ hit.1 hit.2
  change (f (packed q))[(Complexity.pairSnd (packed q)).length]?.getD false = true ↔ b = true
  have index : Complexity.pairSnd (packed q) = q.2 := Complexity.pairSnd_pair _ _
  rw [index, ← ht, List.append_assoc, List.getElem?_append_right le_rfl]
  simp

/-- The threshold depends only on the program, not on the point or its kind. -/
theorem rejects_eventually (f : List Bool → List Bool) (hf : f ∈ Complexity.FP) :
    ∀ᶠ k : ℕ in atTop, ∀ z : Point, Exceptional z ∨ Switch z →
      ∀ q : Query, profile q k = z k → ¬ Follow.Ext q (f (packed q)) := by
  obtain ⟨n, verify⟩ := transfers (Follow.success hf)
  have poly : nextBit f ∈ Complexity.P := Complexity.FPPred.mem_P
    (Complexity.FPPred.getBit hf (Complexity.UnaryFn.length Complexity.pairSnd_mem_FP))
  obtain ⟨m, readBit⟩ := transfers poly
  refine (eventually_ge_atTop (max n m)).mono ?_
  intro k hk z hz q eq hit
  have pass (p : Query) (ep : profile p k = z k) : Follow.Ext p (f (packed p)) := by
    have sameTest := verify k ((le_max_left n m).trans hk) q p (eq.trans ep.symm)
    obtain ⟨r, er, hr⟩ := sameTest.mp ⟨q, rfl, hit⟩
    have e : p = r := packed_injective er
    subst r
    exact hr
  rcases hz with exc | sw
  · obtain ⟨p, dead, ep⟩ := LimitPoint.recover entry neg exc.2 k
    exact dead ⟨f (packed p), pass p ep⟩
  · obtain ⟨x, hx, ex⟩ := LimitPoint.recover entry (parents false) sw.1 k
    obtain ⟨y, hy, ey⟩ := LimitPoint.recover entry (parents true) sw.2 k
    have sameBit := readBit k ((le_max_right n m).trans hk) x y (ex.trans ey.symm)
    have yesBit : packed y ∈ nextBit f := (reads_forced hy (pass y ey)).mpr rfl
    exact Bool.false_ne_true ((reads_forced hx (pass x ex)).mp (sameBit.mpr yesBit))

theorem rejects {z : Point} (hz : Exceptional z) (f : List Bool → List Bool)
    (hf : f ∈ Complexity.FP) :
    ∃ k, ∀ q : Query, profile q k = z k → ¬ Follow.Ext q (f (packed q)) := by
  obtain ⟨k, h⟩ := (rejects_eventually f hf).exists
  exact ⟨k, h z (Or.inl hz)⟩

theorem rejects_switch {z : Point} (hz : Switch z) (f : List Bool → List Bool)
    (hf : f ∈ Complexity.FP) :
    ∃ k, ∀ q : Query, profile q k = z k → ¬ Follow.Ext q (f (packed q)) := by
  obtain ⟨k, h⟩ := (rejects_eventually f hf).exists
  exact ⟨k, h z (Or.inr hz)⟩

/-- Preprocessing may change the entire input; the witness must still extend
    the original query. The point may vary with the observation level. -/
theorem rejects_rewrite (g : List Bool → List Bool) (hg : g ∈ Complexity.FP)
    (f : List Bool → List Bool) (hf : f ∈ Complexity.FP) :
    ∀ᶠ k : ℕ in atTop, ∀ z : Point, Exceptional z ∨ Switch z →
      ∀ q : Query, profile q k = z k → ¬ Follow.Ext q (f (g (packed q))) :=
  rejects_eventually (f ∘ g) (Complexity.mem_FP_comp hg hf)

/-- The same obstruction holds along any convergent family of real queries. -/
theorem rejects_along {ι : Type*} {l : Filter ι} {q : ι → Query} {z : Point}
    (hz : Exceptional z ∨ Switch z) (hq : Tendsto (fun i => profile (q i)) l (𝓝 z))
    (g : List Bool → List Bool) (hg : g ∈ Complexity.FP)
    (f : List Bool → List Bool) (hf : f ∈ Complexity.FP) :
    ∀ᶠ i in l, ¬ Follow.Ext (q i) (f (g (packed (q i)))) := by
  obtain ⟨k, h⟩ := (rejects_rewrite g hg f hf).exists
  have n : {z k} ∈ 𝓝 (z k) := (isOpen_discrete _).mem_nhds (Set.mem_singleton _)
  have e : ∀ᶠ i in l, profile (q i) k = z k := (hq.apply_nhds k) n
  exact e.mono fun i hi => h z hz (q i) hi

end HardAnswers
