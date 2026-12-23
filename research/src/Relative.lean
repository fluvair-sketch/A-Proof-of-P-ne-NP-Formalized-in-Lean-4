import FirstContact

/-! # Jointly read the reference and current histories

The reference and cursor are full legal records over the same public word.
The feedback rule consumes a relative bit only. This makes the order effect
operational while retaining two indistinguishable simultaneous lifts.
Neither a stored absolute page nor a fresh choice of lift is needed.
-/
namespace Relative
open MagicGrid Rectangle TwinSheet Geometry JointMove FourStroke TwoCopies MemoryBit

abbrev State := Pairing × Pairing
abbrev Display := Screen × Screen

def angle (z : State) := bit z.1 ^^ bit z.2
def display (z : State) : Display := (view z.1,view z.2)
def both (z : State) : State := (mate z.1,mate z.2)
def start (P : Pairing) : State := (P,P)
def applyWord (z : State) (w : List Command) : State := (z.1,walk z.2 w)
def advance (z : State) (a : Command) : State := (z.1,JointMove.move z.2 a)

theorem unchanged (z : State) : display (both z) = display z ∧ angle (both z) = angle z := by
  simp only [display,both,angle,snapshot,toggle]
  exact ⟨trivial,(by decide : ∀ p q : Bool, ((!p) ^^ (!q)) = (p ^^ q)) _ _⟩

theorem no_fixed (z : State) : both z ≠ z := fun e => TwoCopies.free z.1 (congrArg Prod.fst e)

theorem relatives (z t : State) :
    display z = display t ∧ angle z = angle t ↔ t=z ∨ t=both z := by
  constructor
  · rintro ⟨eq,a⟩
    have h : view z.1 = view t.1 := congrArg Prod.fst eq
    have k : view z.2 = view t.2 := congrArg Prod.snd eq
    rcases fiber.mp h with e|e <;> rcases fiber.mp k with f|f
    · exact Or.inl (Prod.ext e f)
    · unfold angle at a
      rw [e,f,toggle] at a
      exact ((by decide : ∀ p q : Bool, (p ^^ q) ≠ (p ^^ !q)) _ _ a).elim
    · unfold angle at a
      rw [e,f,toggle] at a
      exact ((by decide : ∀ p q : Bool, (p ^^ q) ≠ ((!p) ^^ q)) _ _ a).elim
    · exact Or.inr (Prod.ext e f)
  · rintro (rfl|rfl)
    · exact ⟨rfl,rfl⟩
    · exact ⟨(unchanged _).1.symm,(unchanged _).2.symm⟩

theorem update (z : State) (a : Command) :
    angle (advance z a) = (angle z ^^ charge (view z.2) a) := by
  simp only [angle,advance,MemoryBit.update,Bool.xor_assoc]

theorem public_next {z t : State} (same : display z = display t) (a : Command) :
    display (advance z a) = display (advance t a) := by
  have h : view z.1 = view t.1 := congrArg Prod.fst same
  have k : view z.2 = view t.2 := congrArg Prod.snd same
  exact Prod.ext h (projection k a)

def feed (z : State) : State := advance z (center,angle z)

theorem equivariant (z : State) : feed (both z) = both (feed z) := by
  rw [feed,(unchanged z).2,feed]
  exact Prod.ext rfl (commute _ _)

/-- Reachable states. No branch gets to modify the reference. -/
def after (P : Pairing) (w : List Command) := applyWord (start P) w

theorem two_paths {P : Pairing} (on : showAt P center=true) :
    let u := after P (flat center)
    let v := after P (block center)
    display u = display v ∧ angle u = false ∧ angle v = true := by
  simp only [after,applyWord,start,angle,display,(opposite on).1,flat_id,toggle,snapshot]
  exact ⟨trivial, Bool.xor_self _, (by decide : ∀ b : Bool, (b ^^ !b) = true) _⟩

/-- The SAME next function makes the two endpoints observably different.
B changes the control on a hit; A preserves it. -/
theorem feedback {P : Pairing} (on : showAt P center=true) :
    display (feed (after P (flat center))) ≠ display (feed (after P (block center))) := by
  have h := two_paths on
  intro eq
  have diff : view (JointMove.move (walk P (flat center)) (center,angle (after P (flat center)))) =
              view (JointMove.move (walk P (block center)) (center,angle (after P (block center)))) :=
    congrArg Prod.snd eq
  rw [h.2.1,h.2.2,flat_id,(opposite on).1] at diff
  have obs := congrArg (fun v : Screen => v.2 (control center)) diff
  simp only [known,steering,key_eq,on,show showAt (mate P) center = true from
    (stays _ _ _ _).trans on,Bool.true_and,Bool.xor_false,Bool.xor_true] at obs
  exact (by decide : ∀ p : Bool, p ≠ !p) _ obs

theorem no_stateless {P : Pairing} (on : showAt P center=true) :
    ¬ ∃ f : Display → Display, ∀ w : List Command, w.length=4 →
      f (display (after P w)) = display (feed (after P w)) := by
  rintro ⟨f,ok⟩
  exact feedback on ((ok (flat center) rfl).symm.trans
    ((congrArg f (two_paths on).1).trans (ok (block center) rfl)))

/- A scheduler sees only the display and the relative measurement. Its
own memory space is arbitrary. This includes adaptive strategies and
strategies which store every previous observation. -/
variable {M : Type} (strategy : M → Display → Bool → M × Command)

def tick (v : M × State) : M × State :=
  let out := strategy v.1 (display v.2) (angle v.2)
  (out.1,advance v.2 out.2)

theorem parallel (z : State) (m : M) (n : ℕ) :
    (tick strategy)^[n] (m,both z) =
    ((tick strategy)^[n] (m,z) |>.1, both ((tick strategy)^[n] (m,z)).2) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,Function.iterate_succ_apply']
    simp only [tick,(unchanged _).1,(unchanged _).2]
    simp only [advance,both,commute]
end Relative
