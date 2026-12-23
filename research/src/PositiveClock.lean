import PositiveKernel

/-! No negative reply is used at the positive terminal.
The two clocks have a prescribed common stop. With all labelled
positive slots, the odd source forbids lossless passage. With the
same original witness choices but only the indispensable tags, the
source disappears without changing a single external answer. -/
namespace BarrierRoundTrip.Positive
open Complexity
open Stars (W live)
open Thread (best ports)
open Preset (oddBit)
open Together (Interval face zero)
open TwistSeal (Rail)
open FiberBalance (Rails)
open scoped Classical
noncomputable section

def baseSlots (x y : W) (d s : Bool) :=
  (ports x).filter fun a => live y (port d s false a)

theorem base_witness (x a b : W) (d s : Bool) :
    admits d x a s false b ↔ witness x a b :=
  ⟨And.left,fun yes => ⟨yes,by simp⟩⟩

theorem base_same {x y : W} (ok : compiled x y) (d s : Bool) :
    baseSlots x y d s=supported x := by
  ext a
  rw [baseSlots,supported,Finset.mem_filter,Finset.mem_filter]
  apply and_congr_right
  intro p
  rw [ok.2.2 a (Thread.allowed.mp p),active,yes]
  exact exists_congr fun b => base_witness _ _ _ _ _

def measured (card : Bool → ℕ) (duration : ℕ) : Rail :=
  fun s => oddBit (card s * duration)
def markedLaw (card : Bool → ℕ) (n A B : ℕ) :=
  ∃ (v : Rails) (r : ℤ → Bool),
    (∀ j : ℤ, -(n:ℤ) ≤ j → j ≤ n → ∀ s,
      ((v (j-1) s ^^ v j s) ^^ r j) = (decide (j=0) && measured card 1 s)) ∧
    v (-(n:ℤ)-1)=measured card A ∧ v n=measured card B

def allCounts (x y : W) (d : Bool) := fun s => (slots x y d s).card
def baseCounts (x y : W) (d : Bool) := fun s => (baseSlots x y d s).card

theorem loaded {x y : W} (b : compiled x y) (d : Bool) (t : ℕ) :
    measured (allCounts x y d) t = if d then face (oddBit t) else zero := by
  have eq : ∀ s, measured (allCounts x y d) t s=(charge x y d s && oddBit t) :=
    fun s => Together.multiply _ _
  funext s
  rw [eq]
  cases d
  · rw [(balance b).2];rfl
  · rw [(balance b).1];cases s <;> rfl

theorem strict_iff {x y : W} (b : compiled x y) (n A B : ℕ) :
    markedLaw (allCounts x y true) n A B ↔ oddBit A ≠ oddBit B := by
  have source (j : ℤ) (s : Bool) :
      (decide (j=0) && measured (allCounts x y true) 1 s) = TwistSeal.charge j s := by
    rw [loaded b]
    cases s <;> rfl
  constructor
  · rintro ⟨v,r,h,inlet,outlet⟩
    simp_rw [source] at h
    have jump := TwistSeal.jump (n:=n) (x:=v) (r:=r) h
    have count (t : ℕ) : TwistSeal.flux (measured (allCounts x y true) t) = oddBit t := by
      rw [loaded b,ite_eq_left rfl,TwistSeal.flux,face,face];simp
    rw [inlet,outlet,count,count] at jump
    exact Ne.symm jump
  · intro ne
    let v : Rails := fun j => if j<0 then face (oddBit A) else face (oddBit B)
    refine ⟨v,fun _ => false,?_,?_,?_⟩
    · intro j _ _ s
      rw [source]
      rcases lt_trichotomy j 0 with neg|eq|pos
      · simp [v,neg,show j-1<0 by omega,TwistSeal.charge,neg.ne]
      · subst j
        change (((s && oddBit A) ^^ (s && oddBit B)) ^^ false)= (true && s)
        exact (by decide : ∀ s a b : Bool, a≠b →
          (((s && a) ^^ (s && b)) ^^ false)=(true && s)) _ _ _ ne
      · simp [v,pos.not_gt,show ¬j-1<0 by omega,TwistSeal.charge,pos.ne']
    · rw [loaded b,ite_eq_left rfl];exact ite_eq_left (by omega)
    · rw [loaded b,ite_eq_left rfl];exact ite_eq_right (by omega)

/-- Equal counts on the two rails, even or odd, admit a constant
common-clock trace. Choose the shared central rung accordingly. -/
theorem common (card : Bool → ℕ) (same : card false=card true)
    (n : ℕ) (I : Interval) : markedLaw card n I.alarm I.stopwatch := by
  have e (s : Bool) : measured card 1 s = measured card 1 false := by
    cases s
    · rfl
    · rw [measured,measured,same]
  refine ⟨fun _ => measured card I.alarm,fun j => decide (j=0) && measured card 1 false,
    fun j _ _ s => ?_,rfl,congrArg (measured card) I.totals⟩
  rw [e s,Bool.xor_self,Bool.false_xor]

theorem same_stop {x y : W} (b : compiled x y) (n : ℕ) (I : Interval) :
    I.alarm=I.stopwatch ∧
    ¬markedLaw (allCounts x y true) n I.alarm I.stopwatch ∧
    markedLaw (allCounts x y false) n I.alarm I.stopwatch ∧
    (∀ d, markedLaw (baseCounts x y d) n I.alarm I.stopwatch) := by
  refine ⟨I.totals,fun h => (strict_iff b _ _ _).mp h I.same_parity,
    common _ ?_ n I,fun d => common _ ?_ n I⟩
  · simp only [allCounts,(sizes b).2.2]
  · simp only [baseCounts,base_same b]

/-- On a single encoding of the single problem one may not require
the base program to return all legal extra slots. Its choice t=false
preserves every external witness b. -/
theorem comparison {x y h : W} (b : compiled x y) (top : best x h) (n : ℕ) (I : Interval) :
    (∀ s, admits true x h s false h) ∧
    (∀ s, live y (port true s false h)) ∧
    (∀ a s z, (∃ t, admits true x a s t z) ↔ admits true x a s false z) ∧
    (∀ a s z, admits true x a s false z ↔ admits false x a s false z) ∧
    ¬markedLaw (allCounts x y true) n I.alarm I.stopwatch ∧
    markedLaw (baseCounts x y true) n I.alarm I.stopwatch :=
  ⟨(both_yes top).1,fun s => (common_extension b top).1 true s,
    fun a s z => (external true x a s z).trans (base_witness x a z true s).symm,
    fun a s z => (base_witness x a z true s).trans (base_witness x a z false s).symm,
    (same_stop b n I).2.1,(same_stop b n I).2.2.2 true⟩

end
end BarrierRoundTrip.Positive
#print axioms BarrierRoundTrip.Positive.base_same
#print axioms BarrierRoundTrip.Positive.strict_iff
#print axioms BarrierRoundTrip.Positive.common
#print axioms BarrierRoundTrip.Positive.same_stop
#print axioms BarrierRoundTrip.Positive.comparison
