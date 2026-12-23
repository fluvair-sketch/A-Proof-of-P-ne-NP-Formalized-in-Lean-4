import OwnTruth

/-! An actual finite circuit that rejects every clock value of
the fixed word. Its price is kept separate from the price of the
word itself. -/
namespace CoastlineQ.Own.Time
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next.Coast
open Native
open PNPBlueprint.FixedAlternation
open Quant
open scoped Classical
noncomputable section
variable {j : ℕ} (A : TM j)

def fullCost (w : ℕ) := Table.charge (width w) ((words (width w)).card+1)

theorem lookup (P : Packet) (neg : Negative P.D P.w P.d P.cfg) :
    ∃ C : RawCircuit, candidate P C ∧ C.encode.length≤fullCost P.w ∧
      (∀ r∈rows P, clears P.D P.w P.d P.cfg P.state C r) ∧
      ∀ t m a v, NativeFits P.w t m a →
        (inv P C t m a v=true ↔ ActualTraceInv P.D.toTM P.cfg t m a v) := by
  let S := words (width P.w)
  let R := snapshot P.D P.w P.cfg
  obtain ⟨C,u,k,h⟩ := Table.fit (width P.w) (by unfold width;omega) S R
    (fun _ m => (words_iff _ _).mp m) (Nat.le_succ S.card) (Nat.succ_pos _)
  have actual : inv P C=applyAt P.D P.w R := by
    funext t m a v
    have e := h _ ((words_iff _ _).mpr (Native.fixed (raw:=P.D) (w:=P.w) (t:=t) m a v))
    exact congrArg (fun r : Option Bool => r.getD false) e
  have all (r) : testTrialBits P.D.toTM P.cfg P.d P.w P.state (inv P C) r=true := by
    rw [actual]
    exact reference neg P.state r
  refine ⟨C,⟨u,fun r _ => all r⟩,k,fun r _ => all r,fun t m a v fit => ?_⟩
  rw [actual]
  exact recovers neg.stateFits m a v fit

def ready (j : ℕ) (A : TM j) := max (Park.origin A) (verdictAddr j+1)

theorem fits (x : Qualified A) (l : ready j A≤length A x) (t : ℕ) (h : t<(packet A x).d) :
    NativeFits (packet A x).w t (Park.header A) (high (verdictAddr j)) := by
  obtain ⟨B,_,d⟩ := (Own.legal A x).2.space
  change B+(packet A x).d<2^(packet A x).w at d
  have p : length A x<2^(packet A x).w :=
    lt_of_le_of_lt (by change length A x≤2*length A x+3;omega) Nat.lt_two_pow_self
  unfold ready at l
  refine ⟨by omega,?_,?_,?_,?_⟩
  · change Park.origin A<_;omega
  · change verdictAddr j<_;omega
  · change 1<_;omega
  intro i
  fin_cases i
  · change verdictAddr j+1≤_;omega
  · change verdictAddr j≤_;omega

def excludes (x : Qualified A) (C : RawCircuit) :=
  ∀ t<(packet A x).d, Binary.observe C (word A (length A x) t)=false

theorem finite (x : Qualified A) (l : ready j A≤length A x) :
    ∃ C : RawCircuit, candidate (packet A x) C ∧ excludes A x C ∧
      (length A x)^3<C.encode.length ∧ C.encode.length≤fullCost (packet A x).w := by
  obtain ⟨C,w,k,pass,v⟩ := lookup (packet A x) (Own.legal A x).2
  refine ⟨C,w,?_,lt_of_not_ge (fun cheap => no_guard A x ⟨C,⟨w.1,cheap⟩,pass⟩),k⟩
  intro t h
  exact Bool.eq_false_iff.mpr
    (mt (v t _ _ ink (fits A x l t h)).mp (Truth.absent A x t))

def cost (x : Qualified A) (b : ℕ) :=
  ∃ C : RawCircuit, candidate (packet A x) C ∧ excludes A x C ∧ C.encode.length=b

/-- The minimum is taken over circuits protecting only the one
fixed word at all its variable times, not over full Q certificates. -/
theorem minimum (norm : Reset.marked A) :
    ∃ N, ∀ x : Qualified A, N≤length A x →
      ∃ b, cost A x b ∧ (∀ c, cost A x c → b≤c) ∧
        (length A x)^3<1024*b ∧ b≤fullCost (packet A x).w := by
  obtain ⟨N,h⟩ := single A norm
  refine ⟨max N (ready j A),fun x l => ?_⟩
  obtain ⟨a,b⟩ := max_le_iff.mp l
  obtain ⟨C,w,v,_,k⟩ := finite A x b
  have good : cost A x C.encode.length := ⟨C,w,v,rfl⟩
  have any : ∃ b, cost A x b := ⟨_,good⟩
  refine ⟨Nat.find any,Nat.find_spec any,fun _ t => Nat.find_min' any t,?_,
    (Nat.find_min' any good).trans k⟩
  obtain ⟨G,u,no,e⟩ := Nat.find_spec any
  rw [←e]
  apply lt_of_not_ge
  intro low
  obtain ⟨t,time,yes⟩ := h x a G u low
  exact Bool.false_ne_true ((no t time).symm.trans yes)

end
end CoastlineQ.Own.Time
#print axioms CoastlineQ.Own.Time.lookup
#print axioms CoastlineQ.Own.Time.finite
#print axioms CoastlineQ.Own.Time.minimum
