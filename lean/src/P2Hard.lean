import P2Price

/-! The compulsory absent 11 track is a coNP-complete predicate.
For every reliable public gate, occurrence of a returned 11 on a
specified selected ticket is either empty or NP-complete. This is
a language of (source,address) pairs, not just of sources. -/
namespace KnotRoundTrip.Next.Reverse
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Thread (Built Public)
open Plain (sound price)
open Register (Gate)
open scoped Classical
noncomputable section
variable {g : W → W} {D : Gate}

def defect (D : Gate) : Language :=
  {z | missing D (pairFst z) (pairSnd z)}
def strict (D : Gate) : Language :=
  {z | returned D (pairFst z) (pairSnd z)}
def middle (D : Gate) : Language :=
  {z | selected D (pairFst z) (pairSnd z)}

theorem public_middle (p : Public D) : middle D ∈ P := FPPred.mem_P (public_selection p)
theorem nominal (p : Public D) : middle D ∈ NP := P_subset_NP (public_middle p)

theorem peak (b : ∀ x, Built x (g x)) (s : ∀ x, sound x (g x) (D x)) :
    defect D=BarrierRoundTrip.Boundary.peak := by
  ext z;exact obligatory (b _) (s _)

theorem hard_defect (b : ∀ x, Built x (g x)) (s : ∀ x, sound x (g x) (D x)) :
    coNPComplete (defect D) := by
  rw [peak b s];exact BarrierRoundTrip.Boundary.co_complete

theorem occurs (D : Gate) (x a : W) :
    pair x a∈strict D ↔ returned D x a := by simp [strict]

theorem window (D : Gate) (z : W) :
    z∈strict D ↔ z∈middle D ∧ z∉BarrierRoundTrip.Boundary.peak := active D _ _

theorem upper (p : Public D) : strict D∈NP := by
  let v := ThreeSAT.fallbackEncoding
  let t := pair v (Shores.repeated v false)
  have nope : t∈BarrierRoundTrip.Boundary.peak := by
    simp only [t,BarrierRoundTrip.Boundary.peak,Set.mem_ofPred_eq,pairFst_pair,pairSnd_pair]
    exact Thread.zero_case ThreeSAT.fallbackEncoding_not_mem_language
  let f (z : W) := if z∈middle D then z else t
  have q : FPPred (fun z => z∈middle D) := public_selection p
  have quick : f∈FP := q.ite_mem_FP id_mem_FP (constFn_mem_FP _)
  have e : strict D=f ⁻¹' (BarrierRoundTrip.Boundary.peak)ᶜ := by
    ext z
    rw [window,Set.mem_preimage,Set.mem_compl_iff]
    unfold f
    by_cases y : z∈middle D <;> simp [y,nope]
  rw [e]
  exact mem_NP_preimage quick (mem_complClass.mp BarrierRoundTrip.Boundary.co_complete.1)

def address (z : W) := pair (Guard.word z) (Guard.start (Guard.word z))
theorem address_fp : address∈FP := by
  have t := mem_FP_pair Guard.word_fp (mem_FP_comp Guard.word_fp Guard.start_fp)
  exact t

theorem guarded (z : W) :
    address z∈BarrierRoundTrip.Boundary.peak ↔ z∉SAT.language := by
  simp only [address,BarrierRoundTrip.Boundary.peak,Set.mem_ofPred_eq,pairFst_pair,pairSnd_pair]
  exact Guard.top z

theorem forced_middle (b : ∀ x, Built x (g x)) (s : ∀ x, sound x (g x) (D x))
    {z : W} (no : z∉SAT.language) : address z∈middle D := by
  simp only [middle,address,Set.mem_ofPred_eq,pairFst_pair,pairSnd_pair]
  exact (yes01 _ _ _).mp (((obligatory (b _) (s _)).mpr ((Guard.top z).mpr no)).1)

theorem event_at (D : Gate) (z : W) :
    address z∈strict D ↔ address z∈middle D ∧ z∈SAT.language := by
  rw [window,guarded,not_not]

/-- A single nonempty strict fibre gives the yes-instance needed on
the easy branch. Its address is a constant in this reduction. -/
theorem hardness (b : ∀ x, Built x (g x)) (p : Public D)
    (s : ∀ x, sound x (g x) (D x)) (yes : (strict D).Nonempty) :
    NPComplete (strict D) := by
  obtain ⟨ticket,hit⟩ := yes
  have mid : FPPred (fun z => address z∈middle D) :=
    (public_selection p).comp address_fp
  let f (z : W) := if address z∈middle D then address z else ticket
  have poly : f∈FP := mid.ite_mem_FP address_fp (constFn_mem_FP _)
  refine ⟨upper p,SAT.NPHard_language.of_reduction ⟨f,poly,fun z => ?_⟩⟩
  unfold f
  by_cases m : address z∈middle D
  · rw [ite_eq_left m,event_at,and_iff_right m]
  have y : z∈SAT.language := Classical.byContradiction fun h => m (forced_middle b s h)
  rw [ite_eq_right m]
  exact iff_of_true y hit

theorem empty_iff (D : Gate) : strict D=∅ ↔ ∀ x a, ¬returned D x a := by
  rw [Set.eq_empty_iff_forall_notMem]
  exact ⟨fun h x a t => h _ ((occurs D x a).mpr t),fun h z => h _ _⟩

theorem empty_collapse (b : ∀ x, Built x (g x)) (p : Public D)
    (s : ∀ x, sound x (g x) (D x)) (zero : strict D=∅) : P=NP := by
  apply SAT.NPHard_language.P_eq_NP_of_mem_P
  have pred : FPPred (fun z => address z∈middle D) := (public_selection p).comp address_fp
  apply FPPred.mem_P
  refine pred.not.of_iff fun z => ⟨fun t => Classical.byContradiction
    (fun bad => t (forced_middle b s bad)),fun y m => ?_⟩
  have hit := (event_at D z).mpr ⟨m,y⟩
  rw [zero] at hit;exact hit

theorem dichotomy (b : ∀ x, Built x (g x)) (p : Public D)
    (s : ∀ x, sound x (g x) (D x)) :
    (strict D=∅ ∧ P=NP) ∨ NPComplete (strict D) := by
  rcases Set.eq_empty_or_nonempty (strict D) with h|h
  · exact .inl ⟨h,empty_collapse b p s h⟩
  exact .inr (hardness b p s h)

theorem cost_class (b : ∀ x, Built x (g x)) (p : Public D)
    (s : ∀ x, sound x (g x) (D x)) :
    strict D∈P ↔ P=NP := by
  constructor
  · intro fast
    rcases dichotomy b p s with h|h
    · exact h.2
    exact h.2.P_eq_NP_of_mem_P fast
  intro eq;rw [eq];exact upper p

end
end KnotRoundTrip.Next.Reverse
