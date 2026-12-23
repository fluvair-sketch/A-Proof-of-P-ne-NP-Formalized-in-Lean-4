import TwinGap

/-! What is needed beyond the compulsory shared obstruction. The
question is on the second arm only, and uses positive projected addresses.
No promise that a public machine reads the first arm is present. -/
namespace KnotRoundTrip.Next.Twin
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Thread (Public Built)
open Register (Gate)
open scoped Classical
noncomputable section
variable {g : W → W}

def price (g : W → W) (D : Gate) (m : W) :=
  Center.observed g D m (text m true)
def demand (g : W → W) (c : ℕ) :=
  ∀ D, Public D → Center.safe g paths D →
  ∀ B, ∃ z∈SAT.language, B≤z.length ∧ c≤price g D (Guard.word z)

theorem demand_iff (b : ∀ x, Built x (g x)) (c : ℕ) (lo : 3<c) (hi : c≤7) :
    demand g c ↔ P≠NP := by
  constructor
  · intro d eq
    obtain ⟨_,_,p,s,ok⟩ := under b eq
    obtain ⟨z,_,_,paid⟩ := d _ p s 0
    exact not_lt_of_ge (paid.trans_eq (ok (Guard.word z) (always z)).2.2.2) lo
  intro sep D p s B
  obtain ⟨z,yes,l,f⟩ := difficult b p s sep B
  exact ⟨z,yes,l,hi.trans (large b s yes f).2.1⟩

theorem unavoidable_three (b : ∀ x, Built x (g x)) : demand g 3 := by
  intro D _ s B
  have yes : ([]:W)∈SAT.language := ⟨[],rfl,[],rfl⟩
  have test := (Edge.reduction 1 B []).mp yes
  rw [ThreeSAT.language_eq_cnfsat_inter_syntax] at test
  exact ⟨_,test.1,(Edge.short 1 B yes).1,(necessary b s (always _)).2⟩

theorem raw (b : ∀ x, Built x (g x)) :
    (PNP.ArithmeticTransfer.SourceTransfer ↔ demand g 5) ∧
    (PNP.ArithmeticTransfer.SourceTransfer ↔ demand g 7) ∧ demand g 3 :=
  ⟨Positive.Lap.r1_strength.trans (demand_iff b 5 (by decide) (by decide)).symm,
    Positive.Lap.r1_strength.trans (demand_iff b 7 (by decide) (by decide)).symm,
    unavoidable_three b⟩

/-- The minimum permitted at the centre produces a nontrivial
three-strand word for EVERY positive input even assuming P=NP. -/
theorem linked (b : ∀ x, Built x (g x)) {m : W} (yes : m∈SAT.language) :
    let x := text m true
    let D := Reverse.norm (Center.atCenter (Center.issued paths) m)
    Plain.price x (g x) (D x)=3 ∧
    JointLink.linked JointLink.Y x (g x) (D x)=16 ∧
    JointLink.span x (g x) (D x) 0=6 ∧
    ∀ j, Reverse.backward JointLink.x0 (JointLink.Artin.lock JointLink.x0 JointLink.y0 j)
      (Center.atCenter (Center.issued paths) m) x≠1 := by
  let x := text m true
  let A := Center.atCenter (Center.issued paths) m
  have s : Plain.sound x (g x) (A x) := Center.honest b paths m x (arm m true)
  have p : Plain.price x (g x) (Reverse.norm A x)=3 := (optimal b yes).2.2
  have good := Reverse.preserves (b x) s
  refine ⟨p,?_,?_,fun j => (Reverse.detect (b x) s j).1.mpr
    ((Reverse.amounts (b x) s).2.2.1.mp p.ge)⟩
  · rw [(JointLink.connection (b x) good JointLink.Y).1,p];decide
  rw [(JointLink.three (b x) good 0).2.1,p]

theorem big (b : ∀ x, Built x (g x)) {m : W} {D : Gate} (s : Center.safe g paths D)
    (h : 7≤price g D m) :
    let x := text m true
    let A := Reverse.norm (Center.atCenter D m)
    144≤JointLink.linked JointLink.Y x (g x) (A x) ∧
    14≤JointLink.span x (g x) (A x) 0 := by
  let x := text m true
  let A := Center.atCenter D m
  have p : 7≤Plain.price x (g x) (Reverse.norm A x) := h
  have good := Reverse.preserves (D:=A) (b x) (s _ _ (arm m true))
  have e := (JointLink.connection (b x) good JointLink.Y).1
  change JointLink.linked JointLink.Y x (g x) (Reverse.norm A x)=
    (((Plain.price x (g x) (Reverse.norm A x):ℤ)-1)*(-2))^2 at e
  constructor
  · rw [e]
    have l : (7:ℤ)≤Plain.price x (g x) (Reverse.norm A x) := by exact_mod_cast p
    nlinarith
  rw [(JointLink.three (b x) good 0).2.1];omega
end
end KnotRoundTrip.Next.Twin
