import ClockPreset

/-! Preset clock experiment. Use one bit per counted tick, in the
XOR arithmetic of the project. Both sides start with exactly K15.f
and toggle each coordinate per tick. Both fillings remain odd and
nonconstant. The ordinary board, ports and the Cauchy anchor do not
depend on the clock. -/
namespace BarrierRoundTrip.Preset
open Complexity
open Weave.OddCube (Corner Filling bitXor add parity conv)
open Weave.Cauchy (encode half)
open SecondExchange
open Stars (W vertex)
open Thread (Built ports)
open scoped Classical
noncomputable section

def mask (b : Bool) : Filling := fun i => bitXor (K15Code.f i) b
def ticks (n : ℕ) := mask (oddBit n)

theorem tick_zero : ticks 0=K15Code.f := by
  funext i
  change bitXor (K15Code.f i) false=_
  cases K15Code.f i <;> rfl

theorem tick_next (n : ℕ) (i : Corner) : ticks (n+1) i= !(ticks n i) := by
  rw [ticks,ticks,mask,mask,odd_add,show oddBit 1=true by decide]
  cases K15Code.f i <;> cases oddBit n <;> rfl

theorem admissible (b : Bool) :
    Weave.OddCube.Odd (mask b) ∧ ¬∃ c, ∀ i, mask b i=c := by
  constructor
  · cases b <;> rfl
  · rintro ⟨c,e⟩
    have bad := (e (K15Code.name false false true)).trans (e (K15Code.name false false false)).symm
    cases b <;> contradiction

theorem codes : encode (mask false)=0x6eb ∧ encode (mask true)=0x6ea := by
  constructor <;> decide

theorem translate (b : Bool) (i : Corner) :
    half (mask b) i = half K15Code.f i ^^^ (if b then 1 else 0) := by
  unfold half mask
  rw [Weave.Cauchy.encode_xor (fun v => K15Code.f (add v i)) (fun _ => b)]
  cases b <;> rfl

theorem note (b c : Bool) (i : Corner) :
    half (mask b) i ^^^ half (mask c) i = if b ^^ c then 1 else 0 := by
  rw [translate,translate]
  generalize half K15Code.f i = v
  have cancel (p q : BitVec 12) : (v ^^^ p) ^^^ (v ^^^ q)=p ^^^ q := by
    rw [← BitVec.xor_assoc,BitVec.xor_comm v p,BitVec.xor_assoc p v v,
      BitVec.xor_self,BitVec.xor_zero]
  rw [cancel];cases b <;> cases c <;> rfl

theorem tapping (z : BitVec 12) (b : Bool) :
    K15Code.read13b (z ^^^ (if b then 1 else 0)) = (K15Code.read13b z ^^ b) := by
  cases b
  · simp
  · rw [ite_eq_left rfl]
    unfold K15Code.read13b
    simp only [BitVec.getLsbD_xor,
      show (1:BitVec 12).getLsbD 0=true by decide,
      show (1:BitVec 12).getLsbD 1=false by decide,
      show (1:BitVec 12).getLsbD 3=false by decide,
      show (1:BitVec 12).getLsbD 4=false by decide,
      show (1:BitVec 12).getLsbD 5=false by decide,
      show (1:BitVec 12).getLsbD 8=false by decide, Bool.xor_false]
    exact (by decide : ∀ x y : Bool, ((x ^^ true) ^^ y)=((x ^^ y) ^^ true)) _ _

theorem answer (b : Bool) (u v w : Bool) :
    K15Code.read13b (half (mask b) (K15Code.name u v w)) =
      (decide (K15Code.bit u + K15Code.bit v + K15Code.bit w = 1) ^^ b) := by
  rw [translate,tapping]
  have eq : K15Code.read13b (K15Code.hit u v w) =
      decide (K15Code.bit u + K15Code.bit v + K15Code.bit w = 1) :=
    Bool.eq_iff_iff.mpr ((K15Code.exact _ _ _).trans decide_eq_true_iff.symm)
  exact congrArg (fun a => a ^^ b) eq

/-- This is a payload on the ordinary one-pass operator, not a
new root formula or a twist of the address. -/
def word (y a : W) (b : Bool) (i : Corner) : BitVec 12 :=
  half (Plain.residue y a (mask b)) i
def verdict (y a : W) (b : Bool) (i : Corner) := K15Code.read13b (word y a b i)

theorem word_form {x y h : W} (ok : Built x y) (u : Shores.hole y h) (a : W)
    (b : Bool) (i : Corner) :
    word y a b i = if a=h then half (mask b) i else 0 := by
  rw [word,Plain.spike ok u]
  split
  · rfl
  · exact (CauchyDrop.zero_iff _).mpr (fun _ => rfl)

theorem response {x y h : W} (ok : Built x y) (u : Shores.hole y h) (a : W)
    (b c : Bool) (i : Corner) :
    (word y a b i ^^^ word y a c i) = if a=h ∧ (b ^^ c)=true then 1 else 0 := by
  rw [word_form ok u,word_form ok u]
  by_cases e : a=h
  · simp only [e,ite_true,true_and,note]
  · simp [e]

theorem opposite {x y h : W} (ok : Built x y) (u : Shores.hole y h)
    (a : W) (b c : Bool) (i : Corner) :
    verdict y a b i ≠ verdict y a c i ↔ a=h ∧ b≠c := by
  rw [verdict,verdict,word_form ok u,word_form ok u]
  by_cases e : a=h
  · simp only [e,ite_true,true_and,translate,tapping]
    cases K15Code.read13b (half K15Code.f i) <;> cases b <;> cases c <;> decide
  · simp [e]

def alarmBit (y a : W) (w : Window) := verdict y a (oddBit w.remaining)
def elapsedBit (y a : W) (w : Window) := verdict y a (oddBit w.elapsed)

theorem exact {x y h : W} (ok : Built x y) (u : Shores.hole y h)
    (w : Window) (a : W) (i : Corner) :
    alarmBit y a w i ≠ elapsedBit y a w i ↔ a=h ∧ w.period%2=1 := by
  rw [alarmBit,elapsedBit,opposite ok u,w.changes.1]

/-- For every corner, the XOR of two 12-bit half-weaves is exactly
the old scalar, not merely a new predicate correlated with it. -/
theorem recovered {x y : W} (ok : Built x y) (w : Window) (odd : w.period%2=1)
    {a : W} (p : a ∈ ports x) (i : Corner) :
    (word y a (oddBit w.remaining) i ^^^ word y a (oddBit w.elapsed) i) =
      Static.value (Static.base y) a := by
  obtain ⟨h,u,_⟩ := Thread.unique ok
  have e : (oddBit w.remaining ^^ oddBit w.elapsed)=true :=
    w.phase.trans (decide_eq_true odd)
  simp only [response ok u,e,and_true]
  apply BitVec.eq_of_toNat_eq
  have numeric := Plain.numeric ok u p
  change (Static.value _ _).toNat=_ at numeric
  rw [numeric]
  split <;> rfl

theorem same_units (y : W)
    (a : W) (w : Window) (i : Corner) :
    verdict y a (oddBit (w.period-w.remaining)) i = elapsedBit y a w i := by
  rw [w.convert.1];rfl

end
end BarrierRoundTrip.Preset
#print axioms BarrierRoundTrip.Preset.admissible
#print axioms BarrierRoundTrip.Preset.codes
#print axioms BarrierRoundTrip.Preset.answer
#print axioms BarrierRoundTrip.Preset.exact
#print axioms BarrierRoundTrip.Preset.recovered
#print axioms BarrierRoundTrip.Preset.same_units
