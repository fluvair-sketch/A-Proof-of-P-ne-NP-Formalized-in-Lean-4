import ZAccess

/-! Uniformity enters a second time at the output. A short uniform
printer of even a *sign-preserving* meridian word for all inputs
would decide SAT. A word for each separate input is much weaker. -/
namespace KnotRoundTrip.Next.Readout
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Thread (Public Built)
open Plain (sound)
open Register (Gate)
open Weave.OddCube (Corner)
open TwistWord (whole hot index)
open Brunnian (magnus groupWord)
open scoped Classical
noncomputable section
variable {g : W → W} {d : Gate}

def Same (g : W → W) (d : Gate) (i : Corner) :=
  ∃ w, Printer w ∧ ∀ x : W, groupWord (w x)=groupWord (whole x (g x) d i)
def SameSign (g : W → W) (d : Gate) (i : Corner) :=
  ∃ w, Printer w ∧ ∀ x : W, (magnus 4 (w x)≤0 ↔ magnus 4 (whole x (g x) d i)≤0)

theorem extracted {u v : Tape} (e : groupWord u=groupWord v) : magnus 4 u=magnus 4 v := by
  rw [magnus,magnus,← Brunnian.map,← Brunnian.map v,e]

theorem weaken {i : Corner} (h : Same g d i) : SameSign g d i := by
  obtain ⟨w,e,p⟩ := h
  exact ⟨w,e,fun x => by rw [extracted (p x)]⟩

theorem decidePositive (b : ∀ x, Built x (g x)) (ok : ∀ x, sound x (g x) (d x)) (i : Corner)
    (h : SameSign g d i) : P=NP := by
  obtain ⟨w,f,t⟩ := h
  apply ThreeSAT.NPHard_language.P_eq_NP_of_mem_P
  exact FPPred.mem_P ((sign f).of_iff fun x =>
    (t x).trans (TwistWord.signs (b x) (ok x) i).1)

theorem lit_hot : magnus 4 hot=1 :=
  (Brunnian.exact _ Brunnian.four).1.mp (fun _ _ _ => rfl)

theorem tiny (b : ∀ x, Built x (g x)) (eq : P=NP) (i : Corner) (ok : ∀ x, sound x (g x) (d x)) :
    SameSign g d i := by
  have p : ThreeSAT.language∈P := by rw [eq];exact ThreeSAT.language_mem_NP
  refine ⟨_,choice p [] hot,fun x => ?_⟩
  rw [(TwistWord.signs (b _) (ok _) _).1]
  by_cases h : x∈ThreeSAT.language
  · rw [ite_eq_left h,Brunnian.zero 4 (by decide) [] rfl];exact iff_of_true le_rfl h
  rw [ite_eq_right h,lit_hot];exact iff_of_false (by decide) h

theorem precise (b : ∀ x, Built x (g x)) (eq : P=NP) (i : Corner)
    (h : ∀ x, Register.exactSecond x (g x) (d x)) : Same g d i := by
  have p : ThreeSAT.language∈P := by rw [eq];exact ThreeSAT.language_mem_NP
  refine ⟨_,choice p [] hot,fun x => ?_⟩
  have m := (Register.characterization _ _ _).mp (h x)
  have s := ((Plain.tight (b _) _).mpr m).1
  by_cases yes : x∈ThreeSAT.language
  · rw [ite_eq_left yes]
    exact ((TwistWord.of_match (b _) m yes).2 i).1.symm
  have a : Sign.total x (Guard.extra d x)=1 := ((TwistWord.signs (b x) s i).2 yes).1
  rw [ite_eq_right yes,TwistWord.whole,groupWord,groupWord,TwistWord.normal _ (b x),a,zpow_one]

theorem target (fp : g∈FP) (b : ∀ x, Built x (g x)) (i : Corner) :
    (P=NP ↔ ∃ d, Public d ∧ (∀ x, sound x (g x) (d x)) ∧ Same g d i) ∧
    (P=NP ↔ ∃ d, Public d ∧ (∀ x, sound x (g x) (d x)) ∧ SameSign g d i) ∧
    (P=NP ↔ ∀ d, Public d → (∀ x, sound x (g x) (d x)) → SameSign g d i) := by
  have a : P=NP → ∃ d, Public d ∧ (∀ x, sound x (g x) (d x)) ∧ Same g d i := by
    intro eq
    obtain ⟨d,f,q,t,_⟩ := TwistWord.under_equality fp b eq
    exact ⟨d,f,q,precise b eq _ t⟩
  refine ⟨⟨a,?_⟩,⟨?_,?_⟩,⟨fun e _ _ => tiny b e _,?_⟩⟩
  · rintro ⟨d,_,q,p⟩;exact decidePositive b q _ (weaken p)
  · intro e
    obtain ⟨d,f,q,p⟩ := a e
    exact ⟨d,f,q,weaken p⟩
  · rintro ⟨d,_,q,p⟩;exact decidePositive b q _ p
  intro h
  have ok : ∀ x, sound x (g x) (Register.deny x) := fun _ => Register.safe_deny _ _
  exact decidePositive b ok i (h Register.deny Register.quick ok)

end
end KnotRoundTrip.Next.Readout
