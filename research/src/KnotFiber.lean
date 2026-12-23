import KnotBraid
import KnotFlux
import LapAnswers

/-! Apply the fixed-boundary theorem to the original ports, packet rule
and synchronized clocks. A switch of two copied bits is an explicitly
introduced representation of occupancy. It has no implicit overpass. -/
namespace KnotRoundTrip.Fiber
open BarrierRoundTrip BarrierRoundTrip.Positive
open Stars (W)
open Thread (best)
open Together (Interval)
open TwistSeal (Rail flux)
open FiberBalance (Rails slot lane bulk cross at_slot)
open Flux
open scoped Classical
noncomputable section

def index (c : Bool → ℕ) : Bool := flux (measured c 1)
def withErrors (c : Bool → ℕ) (n : ℕ) (I : Interval) (e : Rails) :=
  transport n (plus (slot 0 (measured c 1)) e)
    (measured c I.alarm) (measured c I.stopwatch)

theorem exact_errors (c : Bool → ℕ) (n : ℕ) (I : Interval) (e : Rails) :
    withErrors c n I e ↔ bulk n e=index c := by
  rw [withErrors,exact_transport,additive,I.totals]
  have z (v : Rail) : flux (cross v v) = false := by rw [FiberBalance.flux_cross,Bool.xor_self]
  rw [z,bulk,at_slot (by omega) (by omega)]
  exact (by decide : ∀ a b : Bool, (a ^^ b)=false ↔ b=a) _ _

theorem honest (c : Bool → ℕ) (n : ℕ) (I : Interval) :
    markedLaw c n I.alarm I.stopwatch ↔ index c=false := by
  have t : markedLaw c n I.alarm I.stopwatch ↔ withErrors c n I Flux.clear := by
    have atSite (j : ℤ) (s : Bool) :
        (decide (j=0) && measured c 1 s) =
        plus (slot 0 (measured c 1)) Flux.clear j s := by
      by_cases h : j=0 <;> simp [h,plus,cross,slot,Flux.clear,FiberBalance.empty]
    unfold markedLaw withErrors transport
    simp_rw [atSite]
  rw [t,exact_errors,zero_bulk,eq_comm]

theorem one_error (c : Bool → ℕ) (n : ℕ) (I : Interval)
    (j : ℤ) (lo : -(n:ℤ) ≤ j) (hi : j ≤ n) (s : Bool) :
    withErrors c n I (slot j (lane s)) ↔ index c=true := by
  rw [exact_errors,bulk,at_slot lo hi]
  have a : flux (lane s)=true := by cases s <;> rfl
  rw [a,eq_comm]

variable {x y h a w : W}

theorem all_index (b : compiled x y) (d : Bool) : index (allCounts x y d)=d := by
  rw [index,loaded b]
  cases d <;> rfl

theorem printed (b : compiled x y) (e : exhaustive x a w) (n : ℕ) (I : Interval) :
    index (sent a w)=parity y a true := by
  have p := Lap.failure_iff_k15 b e n I
  rw [honest] at p
  exact (by decide : ∀ a b : Bool, (¬a=false ↔ b=true) → a=b) _ _ p

theorem terminal (top : best x h) (ok : validPacket x h w) :
    index (sent h w)=true := by
  obtain ⟨l,r⟩ := actual_count top ok
  simp only [index,flux,measured,l,r]
  rfl

/-- Even with both endpoint vectors fixed to the actual clock readings
one can leave either translation completely clean. Here the chosen cut
is the first column -1 of the n=1 illustration. -/
theorem clean_return (top : best x h) (ok : validPacket x h w) (I : Interval) :
    withErrors (sent h w) 1 I (slot (-1) (lane true)) ∧
    withErrors (sent h w) 1 I (slot 1 (lane true)) ∧
    ¬withErrors (sent h w) 1 I Flux.clear := by
  refine ⟨(one_error _ _ _ _ (by decide) (by decide) _).mpr (terminal top ok),
    (one_error _ _ _ _ (by decide) (by decide) _).mpr (terminal top ok),?_⟩
  rw [exact_errors,zero_bulk,terminal top ok];decide

/-- Extra bit over a named slot, toggled once for each occupied side. -/
def bit (x y : W) (d s : Bool) (p : W × Bool) := decide (p ∈ slots x y d s)
def turn (x y : W) (d s : Bool) (p : W × Bool) (z : Bool) := z ^^ bit x y d s p
def step (x y : W) (d : Bool) (p : W × Bool) := bit x y d false p ^^ bit x y d true p

theorem single (b : compiled x y) (top : best x h) (d : Bool) (p : W × Bool) :
    step x y d p = (d && decide (p=(h,true))) := by
  unfold step bit
  cases d
  · rw [duplicate b false false rfl,duplicate b false true rfl,Bool.xor_self];rfl
  · obtain ⟨eq,off,_⟩ := unmatched b top
    rw [eq]
    by_cases e : p=(h,true)
    · subst p;simp [off]
    · simp [e]

theorem return_bit (b : compiled x y) (top : best x h) (d : Bool) (p : W × Bool)
    (z : Bool) :
    turn x y d true p (turn x y d false p z) =
      (z ^^ (d && decide (p=(h,true)))) := by
  rw [← single b top,turn,turn,step,Bool.xor_assoc]

theorem actual (b : compiled x y) (top : best x h) (d : Bool) :
    step x y d (h,true)=parity y h d ∧
    parity y h d=index (allCounts x y d) ∧
    (∀ n I e, withErrors (allCounts x y d) n I e ↔ bulk n e=parity y h d) := by
  simp only [single b top,kernel b top (Thread.allowed.mpr top.1.1),
    all_index b,exact_errors,decide_true,Bool.and_true]
  exact ⟨trivial,trivial,fun _ _ _ => trivial⟩

def difference (x y : W) (d : Bool) : ℤ :=
  ((slots x y d false).card : ℤ) - (slots x y d true).card

theorem signed (b : compiled x y) (d : Bool) :
    difference x y d = if d then 1 else 0 := by
  obtain ⟨l,r,s⟩ := sizes b
  cases d
  · simp [difference,s]
  · simp only [difference,ite_true]; omega

/-- The integer convention "one positive generator per left slot,
one negative generator per right slot" gives exponent ONE here. -/
theorem once (b : compiled x y) (top : best x h) :
    B2.lifts (parity y h true) (difference x y true) ∧
    ¬B2.same (difference x y true) ∧ ¬B2.coloured (difference x y true) := by
  rw [signed b,(unpaired b top).2.1,B2.fox_test]
  unfold B2.lifts B2.same
  decide

end
end KnotRoundTrip.Fiber
