import LastSplit

/-!
# The last repair can be isolated to one actual observation

Fix the least globally sufficient level under collapse. Retain its entire
predecessor level, then add the new probes in a finite order. At the first
working stage one new probe separates EVERY remaining true/false pair.
The lower menu may include other probes of the same level; it is not being
confused with the whole inventory. No growth estimate is used.
-/
namespace PivotFiber
open LivePairs LastSplit Seed PNP
open PNP.TriangleSimulation (Probe inventory signature_component mem_inventory)

def equal (t : Probe) (p : Pair) : Prop := t.answer (code p.1) = t.answer (code p.2)

def remaining (b : ℕ) (s : List Probe) (p : Pair) :=
  opp p ∧ same b p ∧ ∀ t ∈ s, equal t p

def mixed (b : ℕ) (s : List Probe) := ∃ p, remaining b s p

/-- The two hypotheses describe a partially observed positive/negative
conflict and a successful finite repair. The last added probe is decisive. -/
theorem isolate_repair (b : ℕ) (menu : List Probe) (initial : mixed b [])
    (repaired : ¬ mixed b menu) :
    ∃ (s : List Probe) (t : Probe), s ⊆ menu ∧ t ∈ menu ∧
      mixed b s ∧ ∀ p, remaining b s p → ¬ equal t p := by
  induction menu with
  | nil => exact (repaired initial).elim
  | cons t rest ih =>
    by_cases h : mixed b rest
    · refine ⟨rest,t,List.subset_cons_of_subset _ (List.Subset.refl _),List.mem_cons_self,h,?_⟩
      rintro p ⟨op,old,good⟩ eq
      apply repaired
      refine ⟨p,op,old,?_⟩
      intro j hj
      rcases List.mem_cons.mp hj with rfl|h'
      · exact eq
      · exact good j h'
    · obtain ⟨s,u,sub,hu,a,d⟩ := ih h
      exact ⟨s,u,List.subset_cons_of_subset _ sub,List.mem_cons_of_mem t hu,a,d⟩

theorem full (k : ℕ) (p : Pair) :
    same k p ↔ ∀ t ∈ inventory k, equal t p := by
  constructor
  · intro e t ht
    obtain ⟨read,hr⟩ := signature_component ht
    exact (hr (code p.1)).symm.trans ((congrArg read e).trans (hr (code p.2)))
  · intro h
    change (inventory k).map (fun t => Probe.answer t (code p.1)) =
      (inventory k).map (fun t => Probe.answer t (code p.2))
    exact List.map_congr_left h

/-- This is a local obstruction to the renewal rule. `s` is the partial
menu and `t` is a single legal coordinate; all levels below k are included. -/
structure Last (k : ℕ) (s : List Probe) (t : Probe) : Prop where
  positive : 0 < k
  sub : s ⊆ inventory k
  legal : t ∈ inventory k
  fresh : t.degree = k ∨ t.size = k
  witness : mixed (k-1) s
  separates : ∀ p, remaining (k-1) s p → ¬ equal t p

theorem extract {k : ℕ} (pos : 0 < k) (previous : ¬ SolvableAt (k-1))
    (now : SolvableAt k) : ∃ s t, Last k s t := by
  have initial : mixed (k-1) [] := by
    obtain ⟨p,h,e⟩ := (split_iff _).mp ((SolverImage.level_iff _).mpr previous)
    exact ⟨p,h,e,by simp⟩
  have safe : ¬ mixed (k-1) (inventory k) := by
    rintro ⟨p,h,_,report⟩
    exact (SolverImage.level_iff _).mp ((split_iff _).mpr ⟨p,h,(full _ _).mpr report⟩) now
  obtain ⟨s,t,sub,legal,witness,separates⟩ := isolate_repair _ _ initial safe
  refine ⟨s,t,pos,sub,legal,?_,witness,separates⟩
  obtain ⟨⟨lo,hi⟩,⟨lo',hi'⟩⟩ := mem_inventory.mp legal
  by_contra old
  obtain ⟨p,hp⟩ := witness
  have older : t ∈ inventory (k-1) := mem_inventory.mpr ⟨⟨lo,by omega⟩,⟨lo',by omega⟩⟩
  exact separates p hp ((full _ _).mp hp.2.1 t older)

theorem last_characterization {k : ℕ} {s : List Probe} {t : Probe} (h : Last k s t) :
    (∀ j, SolvableAt j ↔ k ≤ j) ∧
    ∀ p, remaining (k-1) s p → ∃ a : State, a.val = p ∧ Hardest a ∧ splitAt a = k := by
  have top : SolvableAt k := by
    by_contra impossible
    obtain ⟨p,hp,eq⟩ := (split_iff k).mp ((SolverImage.level_iff k).mpr impossible)
    have he := (full k p).mp eq
    have rem : remaining (k-1) s p := ⟨hp,lower (by omega : k-1 ≤ k) eq,
      fun u hu => he u (h.sub hu)⟩
    exact h.separates p rem (he t h.legal)
  have last (p) (hp : remaining (k-1) s p) :
      ∃ a : State, a.val = p ∧ Hardest a ∧ splitAt a = k := by
    let a : State := ⟨p,hp.1⟩
    have lo := (depth a (k-1)).mp hp.2.1
    have up := (threshold k).mp top
    have pos := h.positive
    have e : splitAt a = k := by have := up a; omega
    exact ⟨a,rfl,fun b => (up b).trans e.ge,e⟩
  obtain ⟨p,hp⟩ := h.witness
  obtain ⟨a,_,ha,e⟩ := last p hp
  exact ⟨fun j => (first a ha j).trans (by rw [e]),last⟩

theorem supply_to_last (u : Weaving.Supply) : ∃ k s t, Last k s t := by
  obtain ⟨a,h,_⟩ := under_supply u
  have pos : 0 < splitAt a := by
    obtain ⟨t,ht,_⟩ := detector a
    have b := (mem_inventory.mp ht).1
    exact b.1.trans_le b.2
  exact ⟨splitAt a,extract pos (fun ok => (by omega : ¬ splitAt a ≤ splitAt a - 1)
    ((first a h _).mp ok)) ((critical a).mp h)⟩

theorem one_critical_step (he : Complexity.P = Complexity.NP) : ∃ k s t, Last k s t := by
  obtain ⟨u⟩ := ArithmeticTransfer.supply_of_collapse he
  exact supply_to_last u

/-- No implication that a particular additional probe can be ignored. -/
theorem no_final_repair : ArithmeticTransfer.SourceTransfer ↔ ¬ ∃ k s t, Last k s t := by
  rw [ArithmeticTransfer.source_iff_no_supply]
  constructor
  · rintro no ⟨k,s,t,h⟩
    obtain ⟨r,_,good⟩ := ((last_characterization h).1 k).mpr le_rfl
    exact no (Weaving.supply_iff_reader.mpr ⟨r,good⟩)
  · rintro no ⟨u⟩
    exact no (supply_to_last u)
end PivotFiber
