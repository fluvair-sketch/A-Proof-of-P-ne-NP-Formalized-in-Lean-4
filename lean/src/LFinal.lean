import LShear

/-! The same connector word on both sides of the proposed contradiction.
A connector with zero lower-left entry is ineffective on every input.
Every other fixed connector, including Y, has exactly the strength of
the unmodified problem. -/
namespace KnotRoundTrip.Next.JointLink
open Complexity BarrierRoundTrip
open Thread (Built Public)
open Plain (price sound discarded)
open Register (Gate)
open Stars (W)
open scoped Classical
noncomputable section
variable {x y : W} {d : W → Bool} {g : W → W}

def linked (w : Path.Word) (x y : W) (d : W → Bool) :=
  Path.reading (discarded x y d).card w
def requirement (g : W → W) (w : Path.Word) :=
  ∀ D, Public D → (∀ x, sound x (g x) (D x)) → ∃ x, linked w x (g x) (D x)≠0

theorem connection (b : Built x y) (s : sound x y d) (w : Path.Word) :
    linked w x y d=(((price x y d:ℤ)-1)*(Path.walk w).2)^2 ∧
    (linked w x y d=0 ↔ price x y d=1 ∨ (Path.walk w).2=0) ∧
    (linked w x y d=0 ↔ ∀ (G : Type) [Group G] (X Y : G),
       route X (Path.paint X Y w) x y d=1) := by
  have q := Plain.amount b d
  obtain ⟨u,v⟩ := Path.complete (discarded x y d).card w
  refine ⟨?_,?_,?_⟩
  · rw [linked,Path.square,show (price x y d:ℤ)-1=2*((discarded x y d).card:ℤ) by omega]
  · rw [linked,u];omega
  rw [linked,v]
  simp only [wired b s]

theorem trichotomy (fp : g∈FP) (b : ∀ x, Built x (g x)) (w : Path.Word) :
    requirement g w ↔ P≠NP ∧ (Path.walk w).2≠0 := by
  constructor
  · intro h
    constructor
    · apply (Plain.separate fp b).mp
      intro D p s
      obtain ⟨x,u⟩ := h D p s
      have e := (connection (b x) (s x) w).2.1
      have a : price x (g x) (D x)≠1 := fun f => u (e.mpr (Or.inl f))
      refine ⟨x,?_⟩
      rw [Plain.amount (b x)] at a ⊢;omega
    intro empty
    obtain ⟨x,u⟩ := h Register.deny Register.quick (fun _ => Register.safe_deny _ _)
    exact u ((connection (b _) (Register.safe_deny _ _) w).2.1.mpr (.inr empty))
  rintro ⟨sep,e⟩ D p s
  obtain ⟨x,u⟩ := (Plain.separate fp b).mpr sep D p s
  refine ⟨x,fun z => ?_⟩
  have a := ((connection (b _) (s _) _).2.1.mp z).resolve_right e
  omega

def Y : Path.Word := [(false,1)]
theorem plain (fp : g∈FP) (b : ∀ x, Built x (g x)) :
    (PNP.ArithmeticTransfer.SourceTransfer ↔ requirement g Y) ∧
    (P≠NP ↔ requirement g Y) ∧ ¬requirement g [] := by
  have v : (Path.walk Y).2≠0 := by decide
  have e := (trichotomy fp b Y).trans (and_iff_left v)
  exact ⟨Positive.Lap.r1_strength.trans e.symm,e.symm,fun h =>
    (trichotomy fp b []).mp h |>.2 rfl⟩

/-- In the equality direction, all possible connectors are undone by a
single gate that is also exact on the second internal transition. -/
theorem same_gate (fp : g∈FP) (b : ∀ x, Built x (g x)) (eq : P=NP) :
    ∃ D, Public D ∧ (∀ x, sound x (g x) (D x)) ∧
    ∀ x, Register.exactSecond x (g x) (D x) ∧
      (∀ w, linked w x (g x) (D x)=0) ∧
      (∀ (G : Type) [Group G] (X F : G), route X F x (g x) (D x)=1) ∧
      (∀ r, series x (g x) (D x) r=Polynomial.X+4) ∧
      span x (g x) (D x) 0=2 := by
  obtain ⟨D,p,k⟩ := (Register.criterion fp b).mpr eq
  have q x := (Plain.tight (b x) _).mpr ((Register.characterization _ _ _).mp (k x))
  refine ⟨D,p,fun x => (q x).1,fun x =>
    ⟨k x,fun w => (connection (b _) (q x).1 w).2.1.mpr (.inl (q x).2),?_,
      fun r => (result (b _) (q x).1 r).2.1.mpr (q x).2,?_⟩⟩
  · intro G inst X F
    exact (result (b _) (q x).1 0).2.2.mpr (q x).2 G X F
  rw [(three (b _) (q x).1 0).2.1,(q x).2]

theorem exponential (b : Built x y) :
    (Thread.ports x).card=2^(2*x.length+6) ∧
    (∀ w, linked w x y (Register.ideal x)=0) ∧
    ∀ (G : Type) [Group G] (X F : G), route X F x y (Register.ideal x)=1 := by
  obtain ⟨s,k,_,_,size⟩ := Register.exhaustive b
  exact ⟨size,fun w => (connection b s w).2.1.mpr (.inl k),
    (result b s 0).2.2.mpr k⟩

end
end KnotRoundTrip.Next.JointLink
