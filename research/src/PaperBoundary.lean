import PaperScreen

/-! A test of the pressure on the whole input. No efficient decoder
is required in this statement. A compiler must not identify a pair
with distinct correct answers. We ask for identical public words on
the pairs where the selector is irrelevant. Both compilations in
the proof of the implication are on freshly constructed source
instances, never an additional input to the downstream decoder. -/
namespace Elevator.Paper.Boundary
open Complexity Complexity.SAT Middle BarrierRoundTrip
open scoped Classical
noncomputable section

def before (x : W) := Screen.printed false x
def after (x : W) := Screen.printed true x
def Equal (C : W → W) (x : W) := C (before x)=C (after x)
def sameTask (x : W) := (before x∈Circuit.closed ↔ after x∈Circuit.closed)
def sound (C : W → W) := ∀ x, Equal C x → sameTask x
def erases (C : W → W) := ∀ x, sameTask x → Equal C x
def surplus (C : W → W) (x : W) := sameTask x ∧ ¬Equal C x

theorem label (x : W) : sameTask x ↔ x∉SAT.language := by
  have p := (Screen.observation x).2.2.2
  have a : before x∈Circuit.closed := p.1
  rw [sameTask]
  exact ⟨fun h => fun e => p.2.mpr e (h.mp a),
    fun no => iff_of_true a (not_not.mp (mt p.2.mp no))⟩

theorem from_readout {C : W → W} (test : W → Prop)
    (correct : ∀ b x, test (C (Screen.printed b x)) ↔ Screen.printed b x∈Circuit.closed) :
    sound C := by
  intro x e
  unfold Equal before after at e
  exact (correct false x).symm.trans ((iff_of_eq (congrArg test e)).trans (correct true x))

def joint (y : W) := Panel.joint (Panel.pack y [false,false] neutral)
theorem joint_exact (x : W) : Equal joint x ↔ sameTask x := by
  rw [label]
  change Panel.image false (Screen.base x) [false,false] neutral =
    Panel.image true (Screen.base x) [false,false] neutral ↔ _
  rw [Panel.collapse_pair _ rfl rfl,Screen.holds]

theorem joint_fast (eq : P=NP) : joint∈FP := by
  have q := mem_FP_pair (mem_FP_pair id_mem_FP (constFn_mem_FP [false,false])) (constFn_mem_FP neutral)
  exact mem_FP_comp q (Panel.cost.mpr eq)

theorem compare {C : W → W} (fp : C∈FP) : FPPred (Equal C) :=
  Board.eq_fp (mem_FP_comp (Screen.uniform false) fp) (mem_FP_comp (Screen.uniform true) fp)

theorem no_extra {C : W → W} (fp : C∈FP) (safe : sound C)
    (m : ℕ) (small : ∀ x, m<(after x).length → sameTask x → Equal C x) : P=NP := by
  let marked := (Outside.short m).filter (fun y => y∉Circuit.closed)
  have atMost := (Outside.test (Outside.short m)).comp (Screen.uniform true)
  have markedTest := (Outside.test marked).comp (Screen.uniform true)
  have check := markedTest.or (atMost.not.and (compare fp).not)
  apply SAT.NPHard_language.P_eq_NP_of_mem_P
  apply FPPred.mem_P
  apply check.of_iff
  intro x
  change (after x∈marked ∨ after x∉Outside.short m ∧ ¬Equal C x) ↔ x∈SAT.language
  by_cases old : (after x).length≤m
  · simp only [marked,Finset.mem_filter,Outside.small,old,true_and,not_true_eq_false,false_and,or_false]
    exact (Screen.observation x).2.2.2.2
  · have e : Equal C x ↔ x∉SAT.language :=
      (Iff.intro (safe x) (small x (lt_of_not_ge old))).trans (label x)
    simp only [marked,Finset.mem_filter,Outside.small,old,false_and,not_false_eq_true,
      true_and,false_or,e,not_not]

theorem exact_cost :
    (∃ C∈FP, sound C ∧ erases C) ↔ P=NP := by
  constructor
  · rintro ⟨C,f,p,q⟩
    exact no_extra f p 0 (fun x _ => q x)
  · intro eq
    exact ⟨joint,joint_fast eq,fun x => (joint_exact x).mp,fun x => (joint_exact x).mpr⟩

def moving := ∀ C∈FP, sound C → ∀ m : ℕ, ∃ x, m<(after x).length ∧ surplus C x

theorem stronger : moving ↔ P≠NP := by
  constructor
  · intro h eq
    obtain ⟨C,f,p,q⟩ := exact_cost.mpr eq
    obtain ⟨x,_,a,v⟩ := h C f p 0
    exact v (q x a)
  · intro ne C f p m
    by_contra fail
    exact ne (no_extra f p m fun x l a =>
      Classical.byContradiction fun v => fail ⟨x,l,a,v⟩)

theorem replay : PNP.ArithmeticTransfer.SourceTransfer ↔ moving :=
  Positive.Lap.r1_strength.trans stronger.symm

end
end Elevator.Paper.Boundary
#print axioms Elevator.Paper.Boundary.joint_exact
#print axioms Elevator.Paper.Boundary.exact_cost
#print axioms Elevator.Paper.Boundary.replay
