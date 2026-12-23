import StopFlux

/-! Run on the physical interval itself, for any length including even.
At time t take the parity of time remaining plus time elapsed on EACH
occupied bundle. The endpoints are exactly the two total durations.
No charge has been inserted in this physical history. -/
namespace BarrierRoundTrip.Together
open Complexity
open Preset (oddBit)
open Stars (W)
open Thread (Built)
open Weave.OddCube (Corner)
open TwistSeal (Rail flux)
open scoped Classical
noncomputable section

def mix (a b : Rail) : Rail := fun s => a s ^^ b s
def zero : Rail := fun _ => false

theorem add_load {x y : W} (b : Built x y) (i : Corner) (m n : ℕ) :
    mix (load x y i m) (load x y i n)=load x y i (m+n) := by
  rw [counted b,counted b,counted b,Preset.odd_add]
  funext s;cases s <;> rfl

theorem unit_load {x y : W} (b : Built x y) (i : Corner) :
    load x y i 1=Plain.input x y i 0 := by
  rw [counted b,Plain.computed b]
  funext s;cases s <;> rfl

/-- The unpaired fibre contributes the same one-tick charge to each
clock's change. It is not absent from either measurement. -/
def physical (x y : W) (i : Corner) (I : Interval) (t : ℕ) :=
  mix (load x y i (I.remaining t)) (load x y i (I.elapsed t))

theorem at_every_tick {x y : W} (b : Built x y) (i : Corner) (I : Interval) (t : ℕ) :
    physical x y i I t = load x y i I.alarm := by
  rw [physical,add_load b,I.invariant]

theorem terminals {x y : W} (b : Built x y) (i : Corner) (I : Interval) :
    physical x y i I I.beginAt = load x y i I.alarm ∧
    physical x y i I I.stopAt = load x y i I.stopwatch := by
  rw [at_every_tick b,at_every_tick b,I.totals];exact ⟨rfl,rfl⟩

theorem tick_change {x y : W} (b : Built x y) (i : Corner) (I : Interval)
    {t : ℕ} (active : I.active t) :
    let q := Plain.input x y i 0
    mix (load x y i (I.remaining t)) (load x y i (I.remaining (t+1)))=q ∧
    mix (load x y i (I.elapsed t)) (load x y i (I.elapsed (t+1)))=q ∧
    mix (physical x y i I t) (physical x y i I (t+1))=zero := by
  have step := I.step t active
  have pair (n : ℕ) : mix (load x y i n) (load x y i (n+1))=Plain.input x y i 0 ∧
      mix (load x y i (n+1)) (load x y i n)=Plain.input x y i 0 := by
    rw [← add_load b,← unit_load b]
    constructor
    · funext s;exact (by decide : ∀ a c : Bool, (a ^^ (a ^^ c))=c) _ _
    · funext s;exact (by decide : ∀ a c : Bool, ((a ^^ c) ^^ a)=c) _ _
  rw [step.1,step.2,at_every_tick b,at_every_tick b]
  exact ⟨(pair _).2,(pair _).1,funext fun s => Bool.xor_self _⟩

/-- The honest clock trace on the left is compared to a law with ONE
additional unpaired source at a user-chosen tick k. -/
def residual (x y : W) (i : Corner) (k : ℕ) (v : ℕ → Rail) (r : ℕ → Bool)
    (t : ℕ) (s : Bool) :=
  ((v t s ^^ v (t+1) s) ^^ r t) ^^ (decide (t=k) && Plain.input x y i 0 s)

theorem measured_residual {x y : W} (b : Built x y) (i : Corner) (I : Interval)
    (k : ℕ) (r : ℕ → Bool) (t : ℕ) (s : Bool) :
    residual x y i k (physical x y i I) r t s =
      (r t ^^ (decide (t=k) && s)) := by
  rw [residual,at_every_tick b,at_every_tick b,Plain.computed b,
    Bool.xor_self,Bool.false_xor,TwistSeal.charge]
  simp

theorem isolated {x y : W} (b : Built x y) (i : Corner) (I : Interval)
    (k : ℕ) (t : ℕ) (s : Bool) :
    residual x y i k (physical x y i I) (fun _ => false) t s=true ↔
      t=k ∧ s=true := by
  rw [measured_residual b];simp

theorem at_marker {x y : W} (b : Built x y) (i : Corner) (I : Interval)
    (k : ℕ) (r : ℕ → Bool) :
    ∃! s, residual x y i k (physical x y i I) r k s=true := by
  simp_rw [measured_residual b]
  refine ⟨!(r k),?_,?_⟩
  · cases r k <;> simp
  · intro s bad
    cases e : r k <;> cases s <;> simp [e] at *

/-- Any trace obeying the postulated local law must have opposite
parities at its two boundary registers. This version indexes actual
ticks and works for both odd and even prescribed durations. -/
theorem arbitrary_trace {x y : W} (b : Built x y) (i : Corner) (I : Interval)
    {k : ℕ} (hk : I.active k) (v : ℕ → Rail) (r : ℕ → Bool)
    (law : ∀ t, I.active t → ∀ s, residual x y i k v r t s=false) :
    flux (v I.stopAt) ≠ flux (v I.beginAt) := by
  have root (t : ℕ) (on : I.active t) :
      flux (v (t+1)) = (flux (v t) ^^ decide (t=k)) := by
    have f := law t on false
    have g := law t on true
    simp only [residual,Plain.computed b,TwistSeal.charge,decide_true,Bool.true_and,
      Bool.and_false,Bool.and_true] at f g
    exact (by decide : ∀ a b c d e z : Bool,
      (((a ^^ c) ^^ e) ^^ false)=false → (((b ^^ d) ^^ e) ^^ z)=false →
      (c ^^ d)=((a ^^ b) ^^ z)) _ _ _ _ _ _ f g
  have order := I.valid
  unfold Interval.active at hk
  have jump (t : ℕ) (lo : I.beginAt ≤ t) (hi : t ≤ I.stopAt) :
      flux (v t)=(flux (v I.beginAt) ^^ decide (k<t)) := by
    induction t,lo using Nat.le_induction with
    | base => simp [show ¬k<I.beginAt by omega]
    | succ t lo ih =>
      rw [root t ⟨lo,hi⟩,ih (by omega)]
      rcases lt_trichotomy t k with lt|eq|gt
      · simp [lt.ne,show ¬k<t by omega,show ¬k<t+1 by omega]
      · subst t;simp
      · simp [gt,gt.ne',show k<t+1 by omega]
  rw [jump _ order le_rfl,decide_eq_true hk.2]
  cases flux (v I.beginAt) <;> decide

theorem impossible {x y : W} (b : Built x y) (i : Corner) (I : Interval)
    {k : ℕ} (hk : I.active k) :
    ¬∃ (v : ℕ → Rail) (r : ℕ → Bool),
      v I.beginAt=load x y i I.alarm ∧ v I.stopAt=load x y i I.stopwatch ∧
      ∀ t, I.active t → ∀ s, residual x y i k v r t s=false := by
  rintro ⟨v,r,L,R,law⟩
  have ne := arbitrary_trace b i I hk v r law
  rw [L,R,I.totals] at ne
  exact ne rfl

end
end BarrierRoundTrip.Together
#print axioms BarrierRoundTrip.Together.at_every_tick
#print axioms BarrierRoundTrip.Together.tick_change
#print axioms BarrierRoundTrip.Together.measured_residual
#print axioms BarrierRoundTrip.Together.isolated
#print axioms BarrierRoundTrip.Together.at_marker
#print axioms BarrierRoundTrip.Together.arbitrary_trace
#print axioms BarrierRoundTrip.Together.impossible
