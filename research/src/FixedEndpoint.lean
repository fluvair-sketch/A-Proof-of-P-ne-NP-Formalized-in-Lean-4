import Rotor

/-! # A fixed board, local joints, and a return to a different history

There are three separate claims: constraints on a pair of actual banks;
a two-lift protocol on their histories; and a conditional whole-search
predicate on arbitrary source queries. Only the last has a complexity claim.
-/
namespace FixedEndpoint
open Rectangle TwinSheet Geometry JointMove FourStroke TwoCopies Relative
open LivePairs LiveFork PNP

/-- Each recorded step is checked by constraints; the target page is not
an input. No reference to the computed successor appears in this definition. -/
inductive Checked : Pairing → List Command → Pairing → Prop where
  | stop (P) : Checked P [] P
  | next {P Q T a w} : law P a Q → Checked Q w T → Checked P (a::w) T

theorem relational (P : Pairing) (w : List Command) (Q : Pairing) :
    Checked P w Q ↔ Q = walk P w := by
  induction w generalizing P with
  | nil =>
    constructor
    · intro h;cases h;rfl
    · intro e;subst Q;exact .stop P
  | cons a w ih =>
    constructor
    · intro h
      cases h with
      | next l t =>
        have e := (ih _).mp t
        rw [deterministic l] at e
        exact e
    · intro e
      exact .next (legal_next P a) ((ih _).mpr e)

theorem mandatory (P : Pairing) (x y : Cell → Pairing)
    (flatPath : ∀ e, Checked P (flat e) (x e))
    (crossPath : ∀ e, Checked P (block e) (y e)) :
    (∀ e, x e = P ∧ (bit (x e) ^^ bit (y e)) = showAt P e) ∧
    ∃ e, bit (x e) ≠ bit (y e) := by
  have spec (e : Cell) : x e = P ∧ (bit (x e) ^^ bit (y e)) = showAt P e := by
    have left := ((relational _ _ _).mp (flatPath e)).trans (flat_id _ _)
    have right : y e = FourStroke.turn P e := (relational _ _ _).mp (crossPath e)
    rw [left,right,phase];simp
  refine ⟨spec,?_⟩
  by_contra! no
  have null : xor P.X P.Y = zero := by
    funext i j
    change showAt P (i,j) = false
    rw [← (spec _).2,no,Bool.xor_self]
  have odd := whole P
  rw [null] at odd
  exact Bool.false_ne_true odd

theorem rotor {z : State} (h : Rotor.enabled z.2) :
    display (Rotor.lap z) = display z ∧ angle (Rotor.lap z) = !angle z ∧
    Rotor.choose (Rotor.lap z) ≠ Rotor.choose z ∧ Rotor.lap (Rotor.lap z) = z :=
  ⟨(Rotor.changes h).1,(Rotor.changes h).2,Rotor.feedback h,Rotor.cycle h⟩

/-- Relative transfer is the next address. No original forced SAT bit
is allowed to change between successful witnesses of the same question. -/
theorem trigger {q : Query} {b : Bool} (f : Forced q b) (trial : Bool)
    (P : Pairing) (on : showAt P center=true) :
    let z : State := (P,FirstContact.exitAt q trial P)
    display z = display (start P) ∧ (Rotor.choose z = Rotor.lower ↔ trial=b) := by
  have h := FirstContact.obligation f trial P on
  refine ⟨Prod.ext rfl (FirstContact.unchanged _ _ _ on),?_⟩
  dsimp only [Rotor.choose,angle]
  rw [← h]
  exact (by decide : ∀ x y : Bool, (if x ^^ y then Rotor.lower else center) = Rotor.lower ↔ y ≠ x)
    (bit P) (bit (FirstContact.exitAt q trial P))

theorem answer_fixed {q : Query} {b i j : Bool} (forced : Forced q b)
    (left : yes (child q i)) (right : yes (child q j)) : i=j :=
  ((forced.2 _).mp left).trans ((forced.2 _).mp right).symm

def NextAddress := ∃ H ∈ Complexity.P, ∀ q : Query,
    FixedTests.packed q ∈ H ↔
    Rotor.choose (MemoryBit.seed,FirstContact.exitAt q true MemoryBit.seed) = Rotor.lower

/-- The input to the hypothetical predictor is just the original packed
question. An already generated trace is explicitly not part of it. -/
theorem criterion : ArithmeticTransfer.SourceTransfer ↔ ¬ NextAddress := by
  have equ (q : Query) :
      Rotor.choose (MemoryBit.seed,FirstContact.exitAt q true MemoryBit.seed) = Rotor.lower ↔
      bit (FirstContact.exitAt q true MemoryBit.seed) ≠ bit MemoryBit.seed := by
    unfold Rotor.choose angle
    dsimp only
    cases bit MemoryBit.seed <;> cases bit (FirstContact.exitAt q true MemoryBit.seed) <;> decide
  rw [FirstContact.boundary]
  unfold NextAddress FirstContact.Predicts
  simp_rw [equ]
end FixedEndpoint
