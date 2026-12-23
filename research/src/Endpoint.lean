import PivotFiber

/-! # Four views of one native obstruction

A finite board, an ordinary input and a point in the closure are not
interchangeable. The contact below is at the same point on both sides.
-/
namespace Endpoint
open Filter Topology PNP LivePairs OnePoint UniversalDirection JointLimit AtPoint

/-- One common point yields a sequence of *ordinary* opposite pairs matching
its first n coordinates. The two queries may change at each stage. -/
theorem coherent {z : Point} (h : Exceptional z) :
    ∃ f : ℕ → Pair, (∀ i, opp (f i)) ∧
      (∀ i, ∀ k ≤ i, profile (f i).1 k = z k ∧ profile (f i).2 k = z k) ∧
      (∀ r : Transfer.Reader, ∀ i ≥ r.level,
        r.answers (f i).1.1 (f i).1.2 = r.answers (f i).2.1 (f i).2.2) ∧
      Tendsto (fun i => both (f i)) atTop (𝓝 (z,z)) := by
  choose x hx vx using realize h.1
  choose y hy vy using realize h.2
  refine ⟨fun i => (x i,y i),fun i => ⟨hx i,hy i⟩,
    fun i k le => ⟨vx i k le,vy i k le⟩,?_,?_⟩
  · intro r i le
    have eq := (entry_eq r.level (x i) (y i)).mp ((vx i _ le).trans (vy i _ le).symm)
    exact congrArg r.decode eq
  · have l : Tendsto (fun i => profile (x i)) atTop (𝓝 z) := by
      refine tendsto_pi_nhds.mpr fun k => tendsto_nhds_of_eventually_eq ?_
      exact (eventually_ge_atTop k).mono (fun i le => vx i k le)
    have r : Tendsto (fun i => profile (y i)) atTop (𝓝 z) := by
      refine tendsto_pi_nhds.mpr fun k => tendsto_nhds_of_eventually_eq ?_
      exact (eventually_ge_atTop k).mono (fun i le => vy i k le)
    exact l.prodMk_nhds r

/-- The SAME z gives a common ultrafilter, a single orthogonal direction and
an original projected boundary. The direction cannot have finite support. -/
theorem at_one_point {z : Point} (h : Exceptional z) :
    ∃ U : Ultrafilter Pair, Centered {p | opp p} z U ∧
      Paired U ∧ gap (OneDirection.delta U) ∧
      (∀ r : Transfer.Reader, OneDirection.delta U (truth - answer r) = 1) ∧
      ∀ s : Finset Query, ¬ ∀ f g : Query → F, (∀ q ∈ s, f q = g q) →
        OneDirection.delta U f = OneDirection.delta U g := by
  obtain ⟨p,hp,_,_,lim⟩ := coherent h
  have close : (z,z) ∈ closure (both '' {p | opp p}) :=
    mem_closure_of_tendsto lim (Eventually.of_forall fun i => ⟨p i,hp i,rfl⟩)
  obtain ⟨U,c,g,b⟩ := one_point_direction (fun _ hg => hg) close
  exact ⟨U,c,to_paired (fun _ hg => hg) c,g,b,no_finite_support g⟩

theorem equivalences :
    (ArithmeticTransfer.SourceTransfer ↔ ∃ z, Exceptional z) ∧
    ((∃ z, Exceptional z) ↔ ∃ L : Dual, gap L) ∧
    ((∃ L : Dual, gap L) ↔ ∃ D, Renewal.Renewable D) ∧
    ((∃ D, Renewal.Renewable D) ↔ ¬ ∃ k s t, PivotFiber.Last k s t) :=
  ⟨one_point,one_point.symm.trans one_direction,
   one_direction.symm.trans Renewal.one_pattern,
   Renewal.one_pattern.symm.trans PivotFiber.no_final_repair⟩

/-- Under collapse the repair at the threshold is carried by one specific
new probe. All preceding tests in that partial menu agree. -/
theorem critical_case (he : Complexity.P = Complexity.NP) :
    ∃ k s t, PivotFiber.Last k s t ∧
      (∀ j, LastSplit.SolvableAt j ↔ k ≤ j) ∧
      ∃ a : Seed.State, LastSplit.Hardest a ∧ Seed.splitAt a = k ∧
        PivotFiber.remaining (k-1) s a.val ∧ ¬ PivotFiber.equal t a.val := by
  obtain ⟨k,s,t,h⟩ := PivotFiber.one_critical_step he
  obtain ⟨low,upper⟩ := PivotFiber.last_characterization h
  obtain ⟨p,hp⟩ := h.witness
  obtain ⟨a,e,hard,first⟩ := upper p hp
  subst p
  exact ⟨k,s,t,h,low,a,hard,first,hp,h.separates a.val hp⟩

/-- No assertion of the premise: the missing mathematical construction is
one mixed LIMIT point, or the local renewal rule in OneAnomaly.one_rule. -/
theorem if_one {z : Point} (h : Exceptional z) :
    ArithmeticTransfer.SourceTransfer ∧ Complexity.P ≠ Complexity.NP :=
  ⟨one_point.mpr ⟨z,h⟩,OneAnomaly.separation h⟩
end Endpoint
