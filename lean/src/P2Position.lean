import P2Packet

/-! A same-track seal has one outside bit. The two K15-side bits
are held fixed in their printed order. These identities characterize
both moving the gap and the information needed to rebase each ticket. -/
namespace KnotRoundTrip.Next.Reverse
open Complexity BarrierRoundTrip
open Stars (W)
open Thread (Built Public ports marked bit)
open Plain (sound price priceAt)
open Register (Gate)
open scoped Classical
noncomputable section

def left (o l : Bool) := o ^^ l
def right (o r : Bool) := r ^^ o
def move (o l r : Bool) := o ^^ (l ^^ r)
def exchange (o t l r : Bool) :=
  left t l = right o r ∧ right t r = left o l
def bill (o l r : Bool) := bit (left o l)+bit (right o r)

theorem conservation (o l r : Bool) : (left o l ^^ right o r)=(l ^^ r) := by
  cases o <;> cases l <;> cases r <;> rfl
theorem unique_anchor (o t l r : Bool) : exchange o t l r ↔ t=move o l r := by
  simp only [exchange]
  cases o <;> cases t <;> cases l <;> cases r <;> decide
theorem either (o l r : Bool) (h : l≠r) :
    left o l≠right o r ∧ bill o l r=1 ∧ ¬exchange o o l r := by
  simp only [exchange]
  cases o <;> cases l <;> cases r <;> first | contradiction | decide
theorem illustration :
    (left false false=false ∧ right false false=false) ∧
    (left false true=true ∧ right false false=false) ∧
    (∀ t, exchange false t true false ↔ t=true) ∧
    (left true true=false ∧ right true false=true) ∧
    (left false false=false ∧ right false true=true) := by
  exact ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩,fun t => unique_anchor _ _ _ _,⟨rfl,rfl⟩,rfl,rfl⟩

def before (D A : Gate) : Gate := fun x a => left (A x a) (D x a)
def after (g : W → W) (D A : Gate) : Gate := fun x a =>
  right (A x a) (D x a ^^ marked (g x) a)
def relocation (g : W → W) (D A : Gate) :=
  ∀ x, ∀ a∈ports x, exchange false (A x a) (D x a) (D x a ^^ marked (g x) a)

theorem point (t d h : Bool) : exchange false t d (d ^^ h) ↔ t=h := by
  rw [unique_anchor]
  cases d <;> cases h <;> rfl

theorem full (g : W → W) (D A : Gate) :
    relocation g D A ↔ ∀ x, Register.exactSecond x (g x) (A x) := by
  simp only [relocation,point,Register.characterization,Plain.matching]

/-- If the author supplies the move from outside, it always exists.
Changing the representation does not require the program to test best. -/
def anchor (g : W → W) : Gate := fun x => marked (g x)
theorem external (g : W → W) (D : Gate) : relocation g D (anchor g) :=
  fun _ _ _ => (point _ _ _).mpr rfl

theorem swap (g : W → W) (D : Gate) (x a : W) :
    before D (anchor g) x a=(D x a ^^ marked (g x) a) ∧
    after g D (anchor g) x a=D x a ∧
    bill (anchor g x a) (D x a) (D x a ^^ marked (g x) a)=priceAt (g x) (D x) a := by
  unfold before after anchor bill priceAt
  cases D x a <;> cases marked (g x) a <;> exact ⟨rfl,rfl,rfl⟩

theorem no_change (g : W → W) (D : Gate) (x : W) :
    (∑ a∈ports x, bill (anchor g x a) (D x a) (D x a ^^ marked (g x) a))=
      price x (g x) (D x) := Finset.sum_congr rfl (fun a _ => (swap _ _ _ a).2.2)

theorem public_iff {g : W → W} (fp : g∈FP) (b : ∀ x, Built x (g x)) (D : Gate) :
    (∃ A : Gate, Public A ∧ relocation g D A) ↔ P=NP := by
  simp only [full]
  exact Register.criterion fp b

theorem pair_public {g : W → W} (fp : g∈FP) (b : ∀ x, Built x (g x)) (D A : Gate)
    (p : Public (before D A)) (q : Public (after g D A)) : P=NP := by
  let f : Gate := fun x a => before D A x a ^^ after g D A x a
  have eq (x a) : f x a=marked (g x) a := by
    unfold f before after
    rw [conservation];cases D x a <;> cases marked (g x) a <;> rfl
  have pub : Public f := ((p.and q.not).or (p.not.and q)).of_iff fun z => by
    change _ ↔ (_ ^^ _)=true
    exact (by decide : ∀ a b : Bool,
      ((a=true ∧ ¬b=true) ∨ (¬a=true ∧ b=true)) ↔ (a ^^ b)=true) _ _
  exact (Register.criterion fp b).mp ⟨f,pub,fun x =>
    (Register.characterization _ _ _).mpr (fun a _ => eq x a)⟩

/-- Matching the first contact for free is different from exchanging
the two physical discrepancies. It changes the original price in
general and leaves the other comparison equal to the hidden mark. -/
theorem align_first {g : W → W} (D : Gate) (x : W) (b : Built x (g x)) :
    (∀ a, before D D x a=false ∧ after g D D x a=marked (g x) a) ∧
    (∑ a∈ports x, bill (D x a) (D x a) (D x a ^^ marked (g x) a))=1 ∧
    ¬sound x (g x) (before D D x) := by
  have both (a) : before D D x a=false ∧ after g D D x a=marked (g x) a := by
    unfold before after;cases D x a <;> cases marked (g x) a <;> exact ⟨rfl,rfl⟩
  refine ⟨both,?_,?_⟩
  · refine Eq.trans (b:=∑ a∈ports x,Plain.weight (g x) a) ?_ (Plain.unit b)
    refine Finset.sum_congr rfl fun a m => ?_
    rw [←Turn.k15 b m]
    cases D x a <;> cases marked (g x) a <;> rfl
  obtain ⟨h,u,_⟩ := Thread.unique b
  exact fun s => u.2 (s h (Thread.allowed.mpr ((b.2.1 _).mp u.1)) (both h).1)
end
end KnotRoundTrip.Next.Reverse
