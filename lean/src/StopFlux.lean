import StopTogether

/-! An independent boundary-value problem on the old straight ladder.
An active channel accrues n ticks and an absent one accrues none.
Use the SAME two families for both clocks. Their parity vector is
computed from the real channel counts, not stipulated at an endpoint.
The internal raw conservation law remains an explicit premise. -/
namespace BarrierRoundTrip.Together
open Complexity
open Stars (W)
open Thread (Built)
open Preset (oddBit)
open Weave.OddCube (Corner)
open TwistSeal (Rail flux)
open FiberBalance (Rails)
open scoped Classical
noncomputable section

def face (b : Bool) : Rail := fun s => s && b
def load (x y : W) (i : Corner) (t : ℕ) : Rail :=
  fun s => oddBit ((Plain.family x y i s).card * t)

theorem multiply (m n : ℕ) : oddBit (m*n) = (oddBit m && oddBit n) := by
  unfold oddBit
  rw [Nat.mul_mod]
  rcases (show m%2=0 ∨ m%2=1 by omega) with h|h <;>
    rcases (show n%2=0 ∨ n%2=1 by omega) with k|k <;> rw [h,k] <;> decide

theorem counted {x y : W} (b : Built x y) (i : Corner) (t : ℕ) :
    load x y i t = face (oddBit t) := by
  funext s
  have h := congrFun (congrFun (Plain.computed b i) (0:ℤ)) s
  simp only [Plain.input,TwistSeal.charge,decide_true,Bool.true_and] at h
  rw [load,multiply,face]
  exact congrArg (fun z => z && oddBit t) h

theorem output {x y : W} (b : Built x y) (i : Corner) (t : ℕ) :
    flux (load x y i t) = oddBit t := by
  rw [counted b,flux,face,face]
  simp

/-- The old inner law with the two designated clock totals at its
left and right ends. In particular there is no orientation reversal. -/
def fits (x y : W) (i : Corner) (n A B : ℕ) :=
  ∃ (v : Rails) (r : ℤ → Bool), Plain.conservative x y i n v r ∧
    v (-(n:ℤ)-1)=load x y i A ∧ v n=load x y i B

/-- This implication is proved with arbitrary independent A and B.
It therefore does not use a contradiction of the common-clock axioms. -/
theorem forced {x y : W} (b : Built x y) (i : Corner) (n A B : ℕ)
    (compatible : fits x y i n A B) : oddBit A ≠ oddBit B := by
  obtain ⟨v,r,flow,L,R⟩ := compatible
  rw [Plain.conservative,Plain.computed b i] at flow
  have jump := TwistSeal.jump (n:=n) (x:=v) (r:=r) flow
  rw [L,R,output b,output b] at jump
  exact Ne.symm jump

/-- Sufficiency: use the two constant half-intervals and zero rungs.
This witnesses the premise when the endpoint parities actually differ. -/
theorem realizable {x y : W} (b : Built x y) (i : Corner) (n A B : ℕ)
    (ne : oddBit A ≠ oddBit B) : fits x y i n A B := by
  let v : Rails := fun j => if j<0 then face (oddBit A) else face (oddBit B)
  refine ⟨v,fun _ => false,?_,?_,?_⟩
  · rw [Plain.conservative,Plain.computed b i]
    intro j _ _ s
    rcases lt_trichotomy j 0 with neg|eq|pos
    · simp [v,neg,show j-1<0 by omega,TwistSeal.charge,neg.ne]
    · subst j
      change (((s && oddBit A) ^^ (s && oddBit B)) ^^ false)= (true && s)
      exact (by decide : ∀ s a b : Bool, a≠b →
        (((s && a) ^^ (s && b)) ^^ false)=(true && s)) _ _ _ ne
    · simp [v,pos.not_gt,show ¬j-1<0 by omega,TwistSeal.charge,pos.ne']
  · rw [counted b];exact ite_eq_left (by omega)
  · rw [counted b];exact ite_eq_right (by omega)

theorem boundary_iff {x y : W} (b : Built x y) (i : Corner) (n A B : ℕ) :
    fits x y i n A B ↔ oddBit A ≠ oddBit B :=
  ⟨forced b i n A B,realizable b i n A B⟩

theorem signal {x y h : W} (b : Built x y) (u : Shores.hole y h)
    (i j : Corner) (n A B : ℕ) :
    (fits x y i n A B ↔
      Preset.verdict y h (oddBit A) j ≠ Preset.verdict y h (oddBit B) j) ∧
    (fits x y i n A B →
      (Preset.word y h (oddBit A) j ^^^ Preset.word y h (oddBit B) j)=1) := by
  constructor
  · rw [boundary_iff b,Preset.opposite b u,and_iff_right rfl]
  · intro flow
    have neq := forced b i n A B flow
    have e : (oddBit A ^^ oddBit B)=true :=
      (by decide : ∀ u v : Bool, u≠v → (u ^^ v)=true) _ _ neq
    rw [Preset.response b u,ite_eq_left ⟨rfl,e⟩]

/-- The clash rejects this combined boundary-value problem only.
The two real clocks themselves are perfectly consistent. -/
theorem collision {x y : W} (b : Built x y) (i : Corner) (n : ℕ) (I : Interval) :
    I.alarm=I.stopwatch ∧
    (fits x y i n I.alarm I.stopwatch → oddBit I.alarm ≠ oddBit I.stopwatch) ∧
    ¬fits x y i n I.alarm I.stopwatch :=
  ⟨I.totals,forced b i n _ _,fun wired => forced b i n _ _ wired I.same_parity⟩

theorem odd_loss {x y : W} (b : Built x y) (i : Corner) (n : ℕ) (I : Interval)
    (v : Rails) (r : ℤ → Bool)
    (L : v (-(n:ℤ)-1)=load x y i I.alarm)
    (R : v n=load x y i I.stopwatch) :
    FiberBalance.bulk n (FiberBalance.inside v r)=true := by
  have eq : PlainSeal.closed n v := by
    rw [PlainSeal.closed]
    intro s;rw [L,R,I.totals]
  have z := PlainSeal.balance n v r
  rw [(PlainSeal.direct _ _).mp eq,show flux FiberBalance.empty=false from rfl,
    Bool.false_xor] at z
  exact z
end
end BarrierRoundTrip.Together
#print axioms BarrierRoundTrip.Together.counted
#print axioms BarrierRoundTrip.Together.forced
#print axioms BarrierRoundTrip.Together.realizable
#print axioms BarrierRoundTrip.Together.boundary_iff
#print axioms BarrierRoundTrip.Together.signal
#print axioms BarrierRoundTrip.Together.collision
#print axioms BarrierRoundTrip.Together.odd_loss
