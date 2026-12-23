import OwnCubeContextReal

/-! Every actual failed return removes the corresponding component
from the common support one step after its new head pair occurs.
The assertion is simultaneous over all physically valid ordered
address pairs and never resets the clock. -/
namespace CoastlineQ.Own.Cube.Context
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next Coast.Native
open Pinned (GoodAt)
open Quant
open scoped Classical
noncomputable section

variable {ι : Type} {f : Rule ι} {P : Packet} {n t k l : ℕ} {A : TM k}
    {C : ι → RawCircuit} {clock : ι → ℕ} {line : ι → Bits}
    {p : Cfg 1 P.D.toTM.Q}

def Returns (P : Packet) (C : ι → RawCircuit) (clock : ι → ℕ) :=
  ∀ i, ∀ z, P.D.toTM.reachesIn (clock i+1) P.cfg z → atHeads P C (clock i+1) z i=false

theorem vanishing (events : ∀ i, Bare.RealAt A l (clock i) (line i))
    (bad : ∀ i, Fault (Shore.page A l) (C i).encode (line i)) :
    Returns (Select.packet A l) C clock := by
  intro i z path
  let P := Select.packet A l
  have problem := Chrono.miss (events i) (bad i)
  obtain ⟨u,y,start,step,label⟩ := events i
  have eq : y=z := TM.reachesIn_right_unique (P.D.toTM.reachesIn_snoc start step) path
  subst z
  have dec : decodeTrialBits (k:=2) P.w P.state (line i) =
      some (.closure (clock i) (viewMeta u) (Slice.heads (viewMeta y)) (Slice.fields u y)) := label
  have no := (problem.at_time _ _ _ dec).2.2
  obtain ⟨_,ctrl,values⟩ := exactLocalStep step (TM.input_cells_eq_of_reachesIn start)
  have state : Staged.after P (viewMeta u) (Slice.fields u y)=viewMeta y := ctrl.symm
  have same : Staged.contents P (viewMeta u) (Slice.heads (viewMeta y)) (Slice.fields u y)=
      NativeJoin.letters ((y.work 0).read) y.output.read := by
    funext j; fin_cases j
    · exact (values (.work (y.work 0).head)).symm
    exact (values (.out y.output.head)).symm
  rw [state,same] at no
  exact no

def Accum (P : Packet) (f : Rule ι) (clock : ι → ℕ) (B t : ℕ) (p : Cfg 1 P.D.toTM.Q) :=
  P.D.toTM.reachesIn t P.cfg p ∧ metaAtMost (B+t) (viewMeta p) ∧
    ∃ x, Carries P f t p x ∧ ∀ i, clock i+1<t → x i=false

theorem carry (clk : P.w=2*n+3) (big : 4096≤n) (codec : Stop.Codec P)
    (space : ∃ B, metaAtMost B (viewMeta P.cfg) ∧ B+P.d<2^P.w)
    (law : Reliable P n f) (all : ∀ r, GoodAt P (mix P f C) r)
    (miss : ∀ i, Chrono.Miss P (inv P (C i)) (line i) (clock i))
    (lost : Returns P C clock) (path : P.D.toTM.reachesIn t P.cfg p) (endAt : t≤P.d) :
    ∃ x, Carries P f t p x ∧ ∀ i, clock i+1<t → x i=false := by
  obtain ⟨B,base,cap,encode⟩ := Reach.capacity codec space
  have walk {d : ℕ} {u v : Cfg 1 P.D.toTM.Q} (r : P.D.toTM.reachesIn d u v) :
      ∀ j, j+d≤P.d → Accum P f clock B j u → Accum P f clock B (j+d) v := by
    induction r with
    | zero => exact fun _ _ old => old
    | @step u y d v step _ ih =>
      intro j room old
      rw [show j+(d+1)=j+1+d by omega]
      apply ih (j+1) (by omega)
      obtain ⟨before,pos,x,ok,rules⟩ := old
      have l : j<P.d := by omega
      refine ⟨P.D.toTM.reachesIn_snoc before step,motion (P:=P) pos step,_,
        advance clk big cap encode codec law all before step l base pos ok,fun i expired => ?_⟩
      change (x i && atHeads P C j u i)=false
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ expired) with prior|equal
      · rw [rules i prior,Bool.false_and]
      rw [←equal,lost i u (by rw [equal];exact before),Bool.and_false]
  have initial : Accum P f clock B 0 P.cfg :=
    ⟨.zero,base,_,start miss codec space all,fun _ impossible => (Nat.not_lt_zero _ impossible).elim⟩
  have h := walk path 0 (by simpa using endAt) initial
  rw [Nat.zero_add] at h
  exact h.2.2

theorem empty (clk : P.w=2*n+3) (big : 4096≤n) (codec : Stop.Codec P)
    (space : ∃ B, metaAtMost B (viewMeta P.cfg) ∧ B+P.d<2^P.w)
    (law : Reliable P n f) (all : ∀ r, GoodAt P (mix P f C) r)
    (miss : ∀ i, Chrono.Miss P (inv P (C i)) (line i) (clock i))
    (lost : Returns P C clock) (path : P.D.toTM.reachesIn t P.cfg p) (endAt : t≤P.d)
    (earlier : ∀ i, clock i+1<t) :
    Carries P f t p (fun _ => false) := by
  obtain ⟨x,ok,off⟩ := carry clk big codec space law all miss lost path endAt
  have allOff : x=(fun _ => false) := funext fun i => off i (earlier i)
  rw [←allOff]
  exact ok

end
end CoastlineQ.Own.Cube.Context
#print axioms CoastlineQ.Own.Cube.Context.vanishing
#print axioms CoastlineQ.Own.Cube.Context.carry
#print axioms CoastlineQ.Own.Cube.Context.empty
