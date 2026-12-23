import ClockCarry

/-! Prescribed times, independent of first-hit latches. The stopwatch
measures elapsed time. The alarm shows absolute time or the remaining
time to the preassigned bell. No wait for a solution is part of its
definition. Net readings subtract the second route from the direct one. -/
namespace BarrierRoundTrip.Preset
open Complexity
open Stars (W)
open Thread (ports allowed Built)
open Weave.OddCube (Corner)
open scoped Classical
noncomputable section

structure Window where
  beginAt : ℕ
  readAt : ℕ
  bell : ℕ
  lo : beginAt ≤ readAt
  hi : readAt ≤ bell

def oddBit (n : ℕ) := decide (n % 2 = 1)

theorem odd_add (a b : ℕ) : oddBit (a+b)=(oddBit a ^^ oddBit b) := by
  unfold oddBit
  by_cases u : a%2=1 <;> by_cases v : b%2=1
  · simp [u,v,show (a+b)%2≠1 by omega]
  · simp [u,v,show (a+b)%2=1 by omega]
  · simp [u,v,show (a+b)%2=1 by omega]
  · simp [u,v,show (a+b)%2≠1 by omega]

namespace Window
variable (w : Window)
def elapsed := w.readAt-w.beginAt
def remaining := w.bell-w.readAt
def period := w.bell-w.beginAt
def shift := oddBit w.period

theorem same_time : w.beginAt+w.elapsed=w.readAt ∧ w.bell-w.remaining=w.readAt ∧
    w.elapsed+w.remaining=w.period := by
  have a := w.lo
  have b := w.hi
  unfold elapsed remaining period
  omega

theorem convert : w.period-w.remaining=w.elapsed ∧ w.period-w.elapsed=w.remaining := by
  have bound := w.same_time.2.2;omega

theorem phase : (oddBit w.remaining ^^ oddBit w.elapsed) = w.shift := by
  rw [← odd_add,Nat.add_comm,w.same_time.2.2]
  rfl

theorem absolute : (oddBit w.readAt ^^ oddBit w.elapsed) = oddBit w.beginAt := by
  have e := odd_add w.beginAt w.elapsed
  rw [w.same_time.1] at e
  rw [e]
  exact (by decide : ∀ b c : Bool, ((b ^^ c) ^^ c)=b) _ _

theorem changes :
    (oddBit w.remaining ≠ oddBit w.elapsed ↔ w.period%2=1) ∧
    (oddBit w.readAt ≠ oddBit w.elapsed ↔ w.beginAt%2=1) := by
  have q : ∀ a b : Bool, a≠b ↔ (a ^^ b)=true := by decide
  rw [q,q,w.phase,w.absolute,shift,oddBit,oddBit,decide_eq_true_iff,decide_eq_true_iff]
  exact ⟨Iff.rfl,Iff.rfl⟩

theorem calibrated (d : ℕ) : w.elapsed ≤ d ↔ w.period-d ≤ w.remaining := by
  have e := w.same_time.2.2;omega

end Window

/-- One public duration and origin, but the two bundles may have
arbitrarily different sampling instants at different addresses. -/
structure Plan where
  base : ℕ
  bell : ℕ
  tick : W → Bool → ℕ
  lo : ∀ a i, base ≤ tick a i
  hi : ∀ a i, tick a i ≤ bell

def fixed (w : Window) : Plan :=
  ⟨w.beginAt,w.bell,fun _ _ => w.readAt,fun _ _ => w.lo,fun _ _ => w.hi⟩

namespace Plan
def atPort (p : Plan) (a : W) (s : Bool) : Window :=
  ⟨p.base,p.tick a s,p.bell,p.lo a s,p.hi a s⟩
def net (x y : W) (i : Corner) (measure : W → Bool → ℤ) :=
  (∑ a ∈ Plain.family x y i false, measure a false) -
  (∑ a ∈ Plain.family x y i true, measure a true)
def seconds (p : Plan) (x y : W) (i : Corner) :=
  net x y i (fun a s => ((p.atPort a s).elapsed : ℤ))
def countdown (p : Plan) (x y : W) (i : Corner) :=
  net x y i (fun a s => ((p.atPort a s).remaining : ℤ))
def absolute (p : Plan) (x y : W) (i : Corner) :=
  net x y i (fun a s => (p.tick a s : ℤ))

/-- The constant term of ANY affine change of time is multiplied
by the imbalance in actual channel counts. No parity encoding yet. -/
theorem affine (x y : W) (i : Corner) (f g : W → Bool → ℤ) (c : ℤ)
    (eq : ∀ a s, f a s + g a s=c) :
    net x y i f + net x y i g =
      c*((Plain.family x y i false).card - ((Plain.family x y i true).card : ℤ)) := by
  have sum (s : Bool) :
      (∑ a ∈ Plain.family x y i s, f a s) + (∑ a ∈ Plain.family x y i s, g a s) =
      (Plain.family x y i s).card*c := by
    rw [← Finset.sum_add_distrib]
    simp only [eq,Finset.sum_const,nsmul_eq_mul]
  rw [net,net,mul_sub,mul_comm c,mul_comm c,← sum false,← sum true]
  omega

theorem balance (p : Plan) {x y : W} (b : Built x y) (i : Corner) :
    p.countdown x y i + p.seconds x y i = (p.bell:ℤ)-p.base ∧
    p.absolute x y i - p.seconds x y i = (p.base:ℤ) := by
  obtain ⟨l,r,_⟩ := Plain.counts b i
  have one : ((Plain.family x y i false).card : ℤ) - (Plain.family x y i true).card=1 := by omega
  constructor
  · unfold countdown seconds
    have e (a : W) (s : Bool) :
        ((p.atPort a s).remaining:ℤ)+(p.atPort a s).elapsed=(p.bell:ℤ)-p.base := by
      have h := p.lo a s
      have k := p.hi a s
      simp only [Window.remaining,Window.elapsed,atPort]
      omega
    rw [affine x y i _ _ _ e,one,mul_one]
  · let g := fun a s => -((p.atPort a s).elapsed:ℤ)
    have e (a : W) (s : Bool) : (p.tick a s:ℤ) + g a s = p.base := by
      have h := p.lo a s
      simp only [g,Window.elapsed,atPort];omega
    have sign : net x y i g = -p.seconds x y i := by
      simp only [net,g,seconds,Finset.sum_neg_distrib];omega
    rw [absolute,sub_eq_add_neg,← sign,affine x y i _ _ _ e,one,mul_one]

/-- If the two routes are sampled at the same time at each address,
the integer difference is precisely the unpaired ticket's reading. -/
theorem localize {x y h : W} (b : Built x y) (u : Shores.hole y h)
    (i : Corner) (f : W → ℤ) :
    net x y i (fun a _ => f a)=f h := by
  have p := allowed.mpr ((b.2.1 _).mp u.1)
  rw [net,(Plain.both b u i).1,(Plain.both b u i).2]
  exact sub_eq_iff_eq_add.mpr (Finset.add_sum_erase (ports x) f p).symm

theorem fixed_values (w : Window) {x y : W} (b : Built x y) (i : Corner) :
    (fixed w).seconds x y i=(w.elapsed:ℤ) ∧
    (fixed w).countdown x y i=(w.remaining:ℤ) ∧
    (fixed w).absolute x y i=(w.readAt:ℤ) := by
  obtain ⟨h,u,_⟩ := Thread.unique b
  exact ⟨localize b u i (fun _ => w.elapsed),localize b u i (fun _ => w.remaining),
    localize b u i (fun _ => w.readAt)⟩
end Plan
end
end BarrierRoundTrip.Preset
#print axioms BarrierRoundTrip.Preset.Window.same_time
#print axioms BarrierRoundTrip.Preset.Window.changes
#print axioms BarrierRoundTrip.Preset.Window.calibrated
#print axioms BarrierRoundTrip.Preset.Plan.balance
#print axioms BarrierRoundTrip.Preset.Plan.fixed_values
