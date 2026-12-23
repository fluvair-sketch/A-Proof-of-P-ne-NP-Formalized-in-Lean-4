import RingActive

/-!
A single test at the same public input can adjudicate the
existential and universal players' designated moves. Existence of
the two uniform programs is equivalent to equality of P and NP.
Neither player is required to win on the other player's inputs.
-/
namespace Elevator.Circuit
open Complexity LivePairs FixedTests BarrierRoundTrip
open scoped Classical
noncomputable section

theorem at_pair (y a v : W) : pair (pair y a) v∈matrix ↔ pass y a v := by
  simp only [matrix,Set.mem_ofPred_eq,pairFst_pair,pairSnd_pair]

theorem uniform_test (y a : W) : completeAt y a ↔ ∀ v, pass y a v := by
  constructor
  · rintro ⟨s,h⟩ v
    exact ⟨s,h _ (first s) _⟩
  · intro h
    have s := (h []).1
    exact (can_cut _ _).1.mpr ⟨s,_,first s,fun v => (h v).2⟩

theorem reject {y a : W} (s : Static.valid y a) (v : W) :
    ¬pass y a v ↔ path y a v ∧ phase v=true := by
  rw [pass,and_iff_right s,not_imp]
  apply and_congr_right
  intro ok
  rw [join s (first s) ok,init_phase]
  cases phase v <;> decide

def chooses (f : W → W) := ∀ y∈closed, completeAt y (f y)
def refutes (g : W → W) :=
  ∀ y a, Static.valid y a → ¬completeAt y a →
    uniformPath y a (g (pair y a)) ∧ phase (g (pair y a))=true

theorem refuter (e : P=NP) : ∃ g∈FP, refutes g := by
  obtain ⟨f,hf,ok⟩ := ReturnSearch.selector e (Polynomial.X+1) (P_compl public_P)
  let g := fun z => normalize (pairFst z) (f z)
  have fwd := mem_FP_comp (mem_FP_pair pairFst_mem_FP hf) normalized_fp
  have good : g∈FP := mem_FP_of_eq fwd fun z => by
    simp only [Function.comp_apply,pairFst_pair,pairSnd_pair,g]
  refine ⟨g,good,fun y a s fail => ?_⟩
  have two := not_not.mp (mt (at_address s).1.mpr fail)
  obtain ⟨v,p,q⟩ := two true
  have bound : v.length≤(pair y a).length+1 := by
    obtain ⟨_,_,w,_⟩ := p
    have len : v.length ≤ (pairFst y).length+1 := SAT.ThreeSAT.witness_length_le _ _ w
    have cap := pairFst_length_le y
    rw [pair_length];omega
  have bad : pair (pair y a) v∈matrixᶜ :=
    mt (at_pair _ _ _).mp ((reject s v).mpr ⟨p,q⟩)
  have existsBad : pair y a∈polyExistsLang (Polynomial.X+1) matrixᶜ := by
    rw [mem_polyExistsLang]
    exact ⟨_,by rw [Polynomial.eval_add,Polynomial.eval_one,Polynomial.eval_X];exact bound,bad⟩
  have selected : ¬pass y a (f (pair y a)) :=
    mt (at_pair _ _ _).mpr (ok (pair y a) existsBad).2
  obtain ⟨p0,p1⟩ := (reject s _).mp selected
  have n := keep s p0
  dsimp only [g]
  rw [pairFst_pair]
  exact ⟨n.1,n.2.1.trans p1⟩

theorem play {f g : W → W} (p : chooses f) (r : refutes g) (y : W) :
    y∈closed ↔ pass y (f y) (g (pair y (f y))) := by
  constructor
  · exact fun m => (uniform_test _ _).mp (p _ m) _
  · intro h
    by_contra no
    have bad := r _ _ h.1 (fun q => no ⟨_,q⟩)
    exact (reject h.1 _).mpr ⟨bad.1.1,bad.2⟩ h

def OnePlay := ∃ f∈FP, ∃ g∈FP, ∀ y,
  y∈closed ↔ pass y (f y) (g (pair y (f y)))

theorem play_iff : OnePlay ↔ P=NP := by
  constructor
  · rintro ⟨f,p,g,q,e⟩
    apply fixed_level.2.1.mp
    have h := mem_FP_pair id_mem_FP p
    have read := mem_FP_pair h (mem_FP_comp h q)
    have red : closed ≤ₚ matrix := ⟨_,read,fun y =>
      (e y).trans (at_pair _ _ _).symm⟩
    exact red.mem_P public_P
  · intro eq
    obtain ⟨f,p,h⟩ := conditional.mpr eq
    obtain ⟨g,q,t⟩ := refuter eq
    exact ⟨_,p,_,q,play h t⟩

/-- The same full board and the same candidate. Under the
hypothesis, the checker is total without changing the quantifier. -/
theorem fixed_address (eq : P=NP) :
    ∃ g∈FP, ∀ y a, completeAt y a ↔ pass y a (g (pair y a)) := by
  obtain ⟨g,p,h⟩ := refuter eq
  refine ⟨g,p,fun y a => ⟨fun c => (uniform_test _ _).mp c _,?_⟩⟩
  intro t
  by_contra no
  have counter := h y a t.1 no
  exact (reject t.1 _).mpr ⟨counter.1.1,counter.2⟩ t

end
end Elevator.Circuit
#print axioms Elevator.Circuit.refuter
#print axioms Elevator.Circuit.play_iff
#print axioms Elevator.Circuit.fixed_address
