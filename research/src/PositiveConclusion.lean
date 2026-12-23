import PositiveVerify

/-! Positive terminal, mandatory surplus, common stopping. The
given-address program below works without any collapse hypothesis.
It does not claim to find the exceptional address or solve the whole
NP-complete problem. The stronger full solver is treated separately. -/
namespace BarrierRoundTrip.Positive
open Complexity
open Thread (best candidate)
open Stars (W)
open Together (Interval)
open scoped Classical
noncomputable section

def sent (a w : W) (s : Bool) :=
  ((Finset.univ : Finset Bool).filter fun t => listed a w s t).card

theorem actual_count {x h w : W} (top : best x h) (p : validPacket x h w) :
    sent h w false=2 ∧ sent h w true=1 := by
  have addr := ((terminal top).2.1 _).mp p.1
  have shape (s t : Bool) : listed h w s t ↔ (true && s && t)=false := by
    rw [complete_list p,addr,← all_at_once top,terminal_ports top]
  have left : (Finset.univ.filter fun t => listed h w false t)=(Finset.univ : Finset Bool) := by
    ext t; simp [shape]
  have right : (Finset.univ.filter fun t => listed h w true t)={false} := by
    ext t; simp [shape]
  simp only [sent,left,right,Finset.card_univ,Fintype.card_bool,Finset.card_singleton]
  constructor <;> trivial

/-- The impossibility already holds for the exact positive output
at h. No witnesses at other addresses are being counted here. -/
theorem sent_law {x h w : W} (top : best x h) (p : validPacket x h w)
    (n : ℕ) (I : Interval) : ¬markedLaw (sent h w) n I.alarm I.stopwatch := by
  have val (j : ℤ) (s : Bool) :
      (decide (j=0) && measured (sent h w) 1 s) = TwistSeal.charge j s := by
    cases s
    · rw [measured,(actual_count top p).1];rfl
    · rw [measured,(actual_count top p).2];rfl
  rintro ⟨v,r,law,L,R⟩
  simp_rw [val] at law
  have jump := TwistSeal.jump (n:=n) (x:=v) (r:=r) law
  rw [L,R,I.totals] at jump
  exact jump rfl

def limit (d : ℕ) (x : W) := (2*x.length+2+Shores.span x+2)^d
def commonStop (s d : ℕ) (x : W) : Interval :=
  ⟨s,s+limit d x,by omega⟩

/-- A single FP machine, with a preset stop depending only on length.
Whenever the supplied address is h, it returns the forced packet.
The packet's local label counts are 2 and 1, although the timers agree. -/
theorem real_program :
    ∃ (k d : ℕ) (M : TM k), ∀ (x h : W), best x h → ∀ s : ℕ,
      let I := commonStop s d x
      let z := pair x h
      let w := self z
      validPacket x h w ∧ exhaustive x h w ∧
      Preset.Machine.atBell M z w I.alarm=true ∧
      Preset.Machine.atBell M z w I.stopwatch=true ∧
      sent h w false=2 ∧ sent h w true=1 ∧
      ∀ n, ¬markedLaw (sent h w) n I.alarm I.stopwatch := by
  obtain ⟨e,k,M,T,time,growth⟩ := self_fp
  obtain ⟨d,_,cap⟩ := PNP.ClockBridge.shifted_clock growth
  refine ⟨k,d,M,fun x h top s => ?_⟩
  let I := commonStop s d x
  have lim : T (pair x h).length ≤ I.alarm := by
    apply (cap _).trans
    change _ ≤ s+limit d x-s
    rw [Nat.add_sub_cancel_left,pair_length,top.1.1];exact le_rfl
  have on := (Preset.Machine.guaranteed M time _ lim).1
  have p := (self_test _ _).mpr top.1
  obtain ⟨l,r⟩ := actual_count top p
  exact ⟨p,(full_self x h).mpr top,on,I.totals ▸ on,l,r,fun n => sent_law top p n I⟩

/-- One NP language and one formula for both wiring choices. -/
theorem result :
    NPComplete task ∧ (give ↔ P=NP) ∧ coNPComplete checkAll ∧
    ∃ g ∈ FP, (∀ x, compiled x (g x)) ∧ coNPComplete (detected g) ∧
      ∀ x, ∃ h, best x h ∧ yes x h ∧
        (∀ s, admits true x h s false h) ∧
        (∀ w, validPacket x h w ↔ w=pair h (bits three)) ∧
        (∀ d s, ∃ t w, Stars.edge (g x) (port d s t h) w) ∧
        parity (g x) h true=true ∧ parity (g x) h false=false ∧
        (∀ a s b, (∃ t, admits true x a s t b) ↔ (∃ t, admits false x a s t b)) ∧
        ∀ n (I : Interval),
          I.alarm=I.stopwatch ∧
          ¬markedLaw (allCounts x (g x) true) n I.alarm I.stopwatch ∧
          markedLaw (allCounts x (g x) false) n I.alarm I.stopwatch := by
  obtain ⟨g,fg,ok⟩ := build
  refine ⟨complete,search.1,check_complete,g,fg,ok,hard_to_mark ok,fun x => ?_⟩
  obtain ⟨h,top,_⟩ := Thread.max_unique x
  have given := unpaired (ok x) top
  refine ⟨h,top,(terminal top).1,(both_yes top).1,(terminal_packet top).1,
    given.2.2.2.1,given.2.1,given.2.2.1,?_,?_⟩
  · exact fun a s z => (external true x a s z).trans (external false x a s z).symm
  · intro n I
    have p := same_stop (ok x) n I
    exact ⟨p.1,p.2.1,p.2.2.1⟩

/-- Problem validity alone, even with three required positive labels,
cannot force the path-conservation axiom. -/
theorem refutes_local_rule (n : ℕ) (I : Interval) :
    ¬∀ x a w, validPacket x a w → markedLaw (sent a w) n I.alarm I.stopwatch := by
  intro all
  obtain ⟨h,top,_⟩ := Thread.max_unique PanelFormula.formula.encode
  have p := (self_test _ _).mpr top.1
  exact sent_law top p n I (all _ _ _ p)
end
end BarrierRoundTrip.Positive
#print axioms BarrierRoundTrip.Positive.actual_count
#print axioms BarrierRoundTrip.Positive.sent_law
#print axioms BarrierRoundTrip.Positive.real_program
#print axioms BarrierRoundTrip.Positive.result
#print axioms BarrierRoundTrip.Positive.refutes_local_rule
