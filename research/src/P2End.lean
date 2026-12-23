import P2Bridge

/-! The new endpoint and the exact missing quantifier.
The unique break on transfer two holds even under the collapse
hypothesis, simultaneously with an empty set of other returns. -/
namespace KnotRoundTrip.Next.Reverse
open Complexity BarrierRoundTrip
open Thread (Built Public best)
open Stars (W)
open Register (Gate)
open Plain (price sound)
open scoped Classical
noncomputable section
variable {g : W → W} {D : Gate}

theorem right_public (g : W → W) (p : Public D) :
    Public (after g (norm D) (anchor g)) := by
  have eq : after g (norm D) (anchor g)=norm D :=
    funext fun x => funext fun a => (swap g (norm D) x a).2.1
  rw [eq];exact fast p

theorem left_iff (b : ∀ x, Built x (g x)) (p : Public D) (s : ∀ x, sound x (g x) (D x)) :
    Public (before (norm D) (anchor g)) ↔ P=NP := by
  rw [←cost_class b p s]
  constructor
  · intro h
    apply FPPred.mem_P
    exact h.of_iff (fun z => read_before (b _) (s _))
  intro h
  have q : FPPred (fun z => z∈strict D) := exists_decisionFn_of_mem_P h
  exact q.of_iff fun z => (read_before (b _) (s _)).symm

def two (g : W → W) :=
  ∀ D : Gate, Public D → (∀ x, sound x (g x) (D x)) →
  ∃ x a h, Second g D x a h
def extra (g : W → W) :=
  ∀ D : Gate, Public D → (∀ x, sound x (g x) (D x)) →
  ∃ x, 2≤(firstSet D x).card
def nonempty (g : W → W) :=
  ∀ D : Gate, Public D → (∀ x, sound x (g x) (D x)) → (strict D).Nonempty

theorem all_to_two (b : ∀ x, Built x (g x)) (sep : P≠NP) : two g := by
  obtain ⟨f,p⟩ := Batch.fix_once
  obtain ⟨c⟩ := Batch.exists_conversion
  intro D u s
  obtain ⟨m,r⟩ := direct p c b u s
  obtain ⟨z,t,o⟩ := (Batch.target p).mp (Positive.Lap.r1_strength.mpr sep) m
  obtain ⟨h,v⟩ := (r z t o).1
  exact ⟨_,_,h,v⟩

theorem one (fp : g∈FP) (b : ∀ x, Built x (g x)) (eq : P=NP) :
    ∃ D : Gate, Public D ∧ (∀ x, sound x (g x) (D x)) ∧ strict D=∅ ∧
    ∀ x, price x (g x) (D x)=1 ∧ price x (g x) (norm D x)=1 ∧
      (firstSet D x).card=1 ∧ (lastSet D x).card=0 ∧
      (∃! h, missing D x h) ∧
      (∀ h, missing D x h →
        before (norm D) (anchor g) x h=false ∧ after g (norm D) (anchor g) x h=true) ∧
      (∀ (G : Type) [Group G] (X F : G), backward X F D x=1) := by
  obtain ⟨D,p,e⟩ := (Register.criterion fp b).mpr eq
  have cheap x := (Plain.tight (b x) _).mpr ((Register.characterization _ _ _).mp (e x))
  have small (x) : price x (g x) (norm D x)=1 := by
    have t := (no_more (b x) D).trans_eq (cheap x).2
    have u := Plain.amount (b x) (norm D x)
    omega
  have no (x a) : ¬returned D x a := by
    intro r
    have big := (amounts (b x) (cheap x).1).2.2.1.mpr ⟨a,r⟩
    rw [small x] at big;omega
  refine ⟨D,p,fun x => (cheap x).1,(empty_iff _).mpr no,fun x => ?_⟩
  have s := (cheap x).1
  obtain ⟨a,_,d,_⟩ := original (b x) s
  have clean := small x
  have z : (lastSet D x).card=0 := by omega
  refine ⟨(cheap x).2,clean,by omega,z,(second (b x) s).1,?_,?_⟩
  · intro h m
    have u := exactly (b x) s ((obligatory (b x) s).mp m)
    exact ⟨u.2.1,u.2.2.1⟩
  intro G inst X F
  rw [factor (b x) s,z,pow_zero,JointLink.Artin.tie];group

theorem answer (fp : g∈FP) (b : ∀ x, Built x (g x)) :
    (PNP.ArithmeticTransfer.SourceTransfer ↔ two g) ∧
    (P≠NP ↔ two g) ∧ (P≠NP ↔ extra g) ∧ (P≠NP ↔ nonempty g) := by
  have a : two g → extra g := by
    intro h d p s
    obtain ⟨x,_,_,r⟩ := h d p s
    exact ⟨x,(amounts (b x) (s x)).2.2.2.mp r.lower⟩
  have c : extra g → nonempty g := by
    intro h d p s
    obtain ⟨x,r⟩ := h d p s
    have t := amounts (b x) (s x)
    obtain ⟨u,v⟩ := t.2.2.1.mp (t.2.2.2.mpr r)
    exact ⟨_,(occurs _ _ _).mpr v⟩
  have fail : nonempty g → P≠NP := by
    intro f eq
    obtain ⟨d,p,s,h,_⟩ := one fp b eq
    have m := f d p s
    rw [h] at m;exact Set.not_nonempty_empty m
  have link : P≠NP ↔ two g := ⟨all_to_two b,fail ∘ c ∘ a⟩
  exact ⟨Positive.Lap.r1_strength.trans link,link,
    ⟨a ∘ link.mp,fail ∘ c⟩,⟨c ∘ a ∘ link.mp,fail⟩⟩
end
end KnotRoundTrip.Next.Reverse
