import VLBoxFault

/-! The controlling distinction is a mathematical one, independent of
runtime. The first claim below rules out cheap row reconstruction from
an endpoint required to be a common witness for A and B. A generally
correct A-selector is not subject to that extra restriction.
-/
namespace VerifierLift.Fault
noncomputable section
open scoped Classical
open Complexity BarrierRoundTrip
open Source (Word)
open VerifierLift.Lattice (Cube dim full bits amount lengthAt formula ratio)
variable {x y : Word} {f : Word → Word} {t : ℕ}

def side (t : ℕ) (y : Word) := lengthAt t (arity y)
def size (t : ℕ) (y : Word) := dim (arity y) (side t y)
def bitCount (t : ℕ) (y : Word) := bits (arity y) (side t y)
def object (t : ℕ) (f : Word → Word) (y : Word) :=
  full (side t y) (predicate f y)

def High (t : ℕ) (f : Word → Word) (y : Word) :=
  (∀ r, Width (object t f y) r → (3*t-1)*size t y ≤ 2*t*r) ∧
  (∀ u : Joint (object t f y), u.precise (bitCount t y) →
     (3*t-1)*size t y*bitCount t y ≤ 2*t*u.cost (bitCount t y))

def Low (t : ℕ) (f : Word → Word) (y : Word) :=
  IsLeast {r | Width (object t f y) r} (size t y) ∧
  IsLeast {m | Pay (object t f y) (bitCount t y) m} (bitCount t y*size t y)

theorem base (t : ℕ) (h : Known.debt f y=0) : Low t f y := by
  have no : ¬∃ z, predicate f y z := fun bad => ((nonzero f y).mp bad) h
  have r := (formula (side t y) (predicate f y)).2.1
  have p := (formula (side t y) (predicate f y)).2.2 (bitCount t y) le_rfl
  rw [amount,ite_eq_right no,add_zero] at r p
  exact ⟨r,p⟩

theorem jump (ht : 2≤t) (f : Word → Word) (y : Word) :
    High t f y ↔ Known.debt f y≠0 := by
  have haux {n : ℕ} (g : Cube n → Prop) (pos : 0<n) :
      (∃ w, g w) ↔ (3*t-1)*dim n (lengthAt t n) ≤ 2*t*amount (lengthAt t n) g := by
    cases n
    · omega
    · exact Lattice.gap _ ht rfl
  have pos : 0<arity y := by unfold arity Shores.span;omega
  have g := ((nonzero f y).symm.trans (haux (predicate f y) pos))
  have h := formula (side t y) (predicate f y)
  constructor
  · exact fun high => g.mpr (high.1 _ h.2.1.1)
  · intro bad
    have eq : (3*t-1)*size t y ≤ 2*t*amount (side t y) (predicate f y) := g.mp bad
    refine ⟨fun r fac => eq.trans (Nat.mul_le_mul_left _ (h.2.1.2 fac)),fun u good => ?_⟩
    have a := (h.2.2 (bitCount t y) le_rfl).2
      (show Pay _ _ (u.cost _) from ⟨u,good,rfl⟩)
    apply le_trans _ (Nat.mul_le_mul_left (2*t) a)
    rw [mul_comm (bitCount t y) (amount _ _),← mul_assoc]
    exact Nat.mul_le_mul_right _ eq

theorem shared (ht : 2≤t) (h : Known.Shared f) (x : Word) (m : ℕ) :
    Anchor.board (m+2) x ∈ Anchor.visible ∧
    2^m ≤ Known.debt f (Anchor.board (m+2) x) ∧
    High t f (Anchor.board (m+2) x) :=
  ⟨Anchor.included _ _,Known.all_shared h _ _,(jump ht _ _).mpr
    ((nonzero _ _).mp (unlimited h _ _))⟩

def Strong (t : ℕ) : Prop :=
  ∀ f ∈ FP, Known.correct f → ∀ N : ℕ, ∃ y ∈ Anchor.visible,
    N ≤ y.length ∧ High t f y

theorem exception (eq : P=NP) (ht : 2≤t) :
    ∃ f ∈ FP, Known.correct f ∧ ¬Known.Shared f ∧ ∀ y, Low t f y ∧ ¬High t f y := by
  obtain ⟨f,hf,correct,zero⟩ := Known.successful eq
  refine ⟨f,hf,correct,fun same => ?_,fun y => ⟨base t (zero y),fun high =>
    (jump ht f y).mp high (zero y)⟩⟩
  exact (jump ht _ _).mp (shared ht same [] 0).2.2 (zero _)

theorem strength (ht : 2≤t) : Strong t ↔ P≠NP := by
  constructor
  · intro hard eq
    obtain ⟨f,hf,ok,_,easy⟩ := exception eq ht
    obtain ⟨y,_,_,high⟩ := hard f hf ok 0
    exact (easy y).2 high
  · intro sep f hf _ N
    obtain ⟨y,vis,large,tag⟩ := at_infinity sep hf N
    exact ⟨y,vis,large,(jump ht f y).mpr ((nonzero _ _).mp tag)⟩

/-- The first universal statement is proved, for arbitrary (even
uncomputable) common selectors. The second is an equivalence only. -/
theorem conclusion (ht : 2≤t) :
    Known.question ∈ P ∧ Known.reply ∈ FP ∧ Known.Shared Known.reply ∧
    (∀ f, Known.Shared f → ∀ x m, High t f (Anchor.board (m+2) x)) ∧
    (∀ f ∈ FP, FPPred (fun z => check f (pairFst z) (pairSnd z))) ∧
    (Strong t ↔ P≠NP) ∧
    (PNP.ArithmeticTransfer.SourceTransfer ↔ Strong t) :=
  ⟨Known.decision,Known.public_fp,Known.shared,fun _ h x m => (shared ht h x m).2.2,
   fun _ hf => check_fp hf pairFst_mem_FP pairSnd_mem_FP,strength ht,
   Positive.Lap.r1_strength.trans (strength ht).symm⟩

end
end VerifierLift.Fault
