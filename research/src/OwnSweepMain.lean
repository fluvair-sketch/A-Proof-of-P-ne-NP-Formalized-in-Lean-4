import OwnSweepScale

/-! One global search, one self-page, one time coordinate for both
deferred signs. Every point of the last rewind has a single tape
supporting the original ordered local checks. -/
namespace CoastlineQ.Own.Sweep
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open Coast.Native (Bits)
open Quant Backward AllBack
open RealAuthor (sourceMachine)
open SweepReal (ctrl)
open scoped Classical
noncomputable section

variable {j c n : ℕ} (M : TM j) {T : ℕ → ℕ}

def Ready (T : ℕ → ℕ) (c : ℕ) :=
  0<c ∧ Basis (sourceMachine M) (RealAuthor.fixed M) (ctrl M true) (ctrl M false)
    T (Contest.allowance c)

def PacketResult (x : Qualified (sourceMachine M)) (T : ℕ → ℕ) (n c : ℕ) :=
  let A := sourceMachine M
  let w := RealAuthor.fixed M
  let b := reach c n
  Entry A w (ctrl M true) (ctrl M false) x T n (Contest.allowance c n) ∧
    History M x (zeroAt A T n) (span (j+2) (T n)) b ∧
    Menu.contrast A w (RealZero.fixed M) x (Menu.moment A T n) b b (2^(n/(2*c)))

theorem combine {x : Qualified (sourceMachine M)}
    (r : Ready M T c) (priced : Priced (sourceMachine M) (RealAuthor.fixed M)
      (ctrl M true) (ctrl M false) x T n c) : PacketResult M x T n c := by
  obtain ⟨entry,wide,choice,sup,bill⟩ := priced
  have bound := time _ _ _ _ entry
  have real := trueWriter _ _ _ _ r.2 entry (Menu.fixed_zeros M)
  exact ⟨entry,history M x wide bound entry.line entry.genuine choice,
    Menu.together _ _ _ x entry.author wide (RealZero.ne M) real sup bill⟩

def statement (T : ℕ → ℕ) (c : ℕ) :=
  let A := sourceMachine M
  let mask := Menu.pin (RealAuthor.fixed M).val
  let number := (ctrl M true).val
  ∃ N, ∀ n≥N, 2^(n/(4*c))<T n ∧ T n≤span (j+2) (T n) ∧ T n≤2^(n/128) ∧
    3*n/4≤spare A T mask number n ∧ Function.Injective (inputAt A T mask number n) ∧
    ∀ y : Bits, y.length=spare A T mask number n →
    ∃ x : Qualified A, (family A).packet x=inputAt A T mask number n y ∧ PacketResult M x T n c

theorem simultaneous (r : Ready M T c) : statement M T c := by
  obtain ⟨N,get⟩ := priced _ _ _ _ r.1 r.2
  refine ⟨N,fun n l => ?_⟩
  obtain ⟨a,b,d,f,g⟩ := get n l
  refine ⟨a,b,d,f,inj _ _ _ _ _,fun y h => ?_⟩
  obtain ⟨x,eq,e⟩ := g y h
  exact ⟨x,eq,combine M r e⟩

theorem main (eq : Complexity.P=Complexity.NP) :
    ∃ (j : ℕ) (M : TM j) (T : ℕ → ℕ) (c : ℕ), Ready M T c ∧ statement M T c := by
  obtain ⟨k,B,t,d,p,r,g⟩ := choose eq
  have ready : Ready B t d := ⟨p,origin B r g⟩
  exact ⟨k,B,t,d,ready,simultaneous B ready⟩

end
end CoastlineQ.Own.Sweep
#print axioms CoastlineQ.Own.Sweep.combine
#print axioms CoastlineQ.Own.Sweep.main
