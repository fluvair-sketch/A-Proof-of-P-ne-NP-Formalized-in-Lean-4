import OwnExact
import OwnTimed
import Complexitylib.Models.TuringMachine.SpaceTime.Internal.Reachability

/-! A priced upstream circuit with no ticket anywhere in a long
initial time interval. It sees both cells because they are consecutive
mandatory work-head reads, not because all memory is observed. -/
namespace CoastlineQ.Own.Bus
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next.Coast.Native
open Quant Quant.Early
open scoped Classical
noncomputable section

def Right (M : TM 1) (q : M.Q) := q≠M.qhalt ∧
  ∀ i w o, (M.δ q i (fun _ => w) o).2.2.2.2.1 0=Dir3.right

theorem through {M D : TM 1} (L : Control.Lift M D) {q : M.Q}
    (h : Right M q) : Right D (L.f q) := by
  refine ⟨fun e => h.1 (L.inj (e.trans L.halt.symm)),fun i w o => ?_⟩
  rw [L.row _ _ _ _ h.1]
  exact h.2 _ _ _

variable {j H t : ℕ} (A : TM j) (x : Qualified A)

theorem moving : Right (machine A).toTM (zones A).readHi := by
  have v : Right (writePackedVerdictTM j) (Control.verdict j).readHi :=
    ⟨(Control.verdict_law j).liveHi,fun _ _ _ => rfl⟩
  have h := through (Control.ordinary (packedPacketReplayTM A) _) v
  have b := through (Control.fused cleanupReplayTM _) h
  have z := through (Control.ordinary nativePacketPrepTM _) b
  exact through (Control.dense (nativePackedCompilerTM A)) z

theorem misses {U : Finset Writable} {ctrl : ℕ → Meta (machine A).toTM.Q}
    {data : ℕ → Writable → Γ} {C : RawCircuit}
    (s : Segment (packet A x) H U ctrl data)
    (read : Reads (packet A x) H U ctrl data (inv (packet A x) C))
    (fit : NativeFits (packet A x).w t (Park.header A) (high (verdictAddr j)))
    (early : t+1<H) (on : ∃ c, (machine A).toTM.reachesIn t (packet A x).cfg c) :
    Binary.observe C (Time.word A (length A x) t)=false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨same,seen⟩ := (read _ _ _ ink fit).mp yes (by omega)
  have hi : (ctrl t).state≠(machine A).toTM.qhalt := by rw [←same];exact (moving A).1
  have next := (s.step t (by omega) hi).1
  have new : (ctrl (t+1)).workHead=verdictAddr j+1 := by
    rw [next,←same]
    change moveIndex (verdictAddr j)
      (((machine A).toTM.δ (zones A).readHi _ (fun _ => _) _).2.2.2.2.1 0)=_
    rw [(moving A).2];rfl
  have cur := (s.heads t (by omega)).1
  rw [←same] at cur
  have later := (s.heads (t+1) early).1
  rw [new] at later
  obtain ⟨c,p⟩ := on
  have info := follows s p (j:=0) (by omega) rfl s.init s.content
  rw [Nat.zero_add] at info
  refine Truth.absent A x t ⟨c,(probeExact_iff _ _ _ _).mpr p,same.trans info.1,?_⟩
  intro i
  apply Eq.trans _ (congrFun info.2 _)
  apply seen
  fin_cases i
  · exact later
  exact cur

def horizon (n : ℕ) := Size.width n/16384
def enough (j : ℕ) (A : TM j) :=
  max (max 268435456 (2^(machine A).w)) (Time.ready j A)

theorem protect (big : enough j A≤length A x) :
    ∃ C : RawCircuit, candidate (packet A x) C ∧ 32*tally C≤Size.width (length A x) ∧
      ∀ t, t+1<horizon (length A x) → Binary.observe C (Time.word A (length A x) t)=false := by
  let n := length A x
  let H := horizon n
  obtain ⟨⟨g,b⟩,a⟩ := (show (268435456≤n ∧ 2^(machine A).w≤n) ∧ Time.ready j A≤n by
    simpa only [enough,max_le_iff,n] using big)
  have low : H≤Size.width n := Nat.div_le_self _ _
  have ul := Size.room A x low
  have neg := (Own.legal A x).2
  obtain ⟨T,f,path,halt,_⟩ := neg.trace
  have long : H<T :=
    lt_of_le_of_lt (Nat.div_le_div_left (by decide : 256≤16384) (by decide))
      (true_time A x path halt (max_le (by omega) b))
  obtain ⟨U,c,data,C,s,w,p,h⟩ := window (P:=packet A x) neg (Size.initial A x) ul
  have ok := correct s w (by rw [read_back];exact h)
  refine ⟨C,⟨w,(inner _ _).mp ok.2.1⟩,?_,?_⟩
  · have fee := priced (D:=machine A) (T:=H) (Size.clock A x) b (by omega) w
      (p.trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))
    have root : 16384≤Nat.sqrt n := Nat.le_sqrt.mpr g
    have l : 16384*n≤Size.width n := by rw [Nat.mul_comm];exact Nat.mul_le_mul_left _ root
    change tally C≤180*(n+H)+1 at fee
    change 32*tally C≤Size.width n
    unfold H horizon at fee
    omega
  intro t early
  change t+1<H at early
  obtain ⟨z,u,_⟩ := TM.reachesIn_prefix_internal path (i:=t) (by omega)
  have d : t<(packet A x).d := lt_of_lt_of_le (by omega : t<H)
    (low.trans (Size.fits A x).le)
  exact misses A x s h (Time.fits A x a t d) early ⟨z,u⟩

end
end CoastlineQ.Own.Bus
#print axioms CoastlineQ.Own.Bus.moving
#print axioms CoastlineQ.Own.Bus.misses
#print axioms CoastlineQ.Own.Bus.protect
