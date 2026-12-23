import OwnCubeProfile

/-! Three consecutive real transitions are enough for a two-input
test of the quantifier bridge. They can be obtained after just two
source steps and without assuming correct self-decision. The radius
and all candidate prices are those of the original packet. -/
namespace CoastlineQ.Own.Cube.Ticks
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next Coast.Native Feedback.Native
open Quant
open scoped Classical
noncomputable section

variable {j l : ℕ} (A : TM j)

def time (l : ℕ) (i : Bool) := Bare.atTime A l 1 (if i then 1 else 2)
def endAt (l : ℕ) := Bare.atTime A l 1 0

theorem successive (l : ℕ) :
    time A l false+1=time A l true ∧ time A l true+1=endAt A l := by
  simp only [time,endAt,Bare.atTime,SweepReal.offset,ite_true,Bool.false_eq_true,ite_false]
  omega

theorem same_clock {u : ℕ} (same : Migrate.Same A l u) :
    time A l=time A u ∧ endAt A l=endAt A u := by
  have d : Bare.delay A l=Bare.delay A u := by
    rw [Bare.delay,Bare.delay,Migrate.equal_payload A same,same]
  have stamp (h) : Bare.atTime A l 1 h=Bare.atTime A u 1 h := by
    rw [Bare.atTime,Bare.atTime,Bare.stopAt,Bare.stopAt,d]
  exact ⟨funext fun _ => stamp _,stamp _⟩

structure Sample (A : TM j) (l : ℕ) where
  C : Bool → RawCircuit
  line : Bool → Bits
  D : RawCircuit
  final : Bits
  data : Context.Ordered A l C (time A l) line D final (endAt A l)
  near : ∀ k, ∃ i, Needle.Flip (C k).encode D.encode i
  different : line false≠line true

private theorem belongs (l h : ℕ) (small : h≤2) :
    Bare.atTime A l 1 h∈Bare.returnTimes A l 2 :=
  Finset.mem_biUnion.mpr ⟨1,Finset.mem_range.mpr (by decide),
    Finset.mem_image.mpr ⟨h,Finset.mem_range.mpr (by omega),rfl⟩⟩

private theorem event {B C : RawCircuit} {t i : ℕ} {r : Bits}
    (hit : Bare.Single A l B t i C r) : Fault (Shore.page A l) C.encode r := by
  refine ⟨hit.1.2,hit.2.2.1,fun z _ => ?_⟩
  rw [Migrate.demand_iff,Migrate.On]
  exact hit.2.2.2.1 z

def Starts (l : ℕ) := ∃ v, A.reachesIn 2 (A.initCfg (Shore.page A l)) v

set_option maxHeartbeats 1200000 in
theorem make : ∃ N, ∀ l, N≤(Shore.page A l).length → Starts A l → Nonempty (Sample A l) := by
  obtain ⟨u,p,rep⟩ := Motion.eventual (Physical.model A).predict
  have pos : 0<Bare.price A u p := by unfold Bare.price Plain.coeff;positivity
  obtain ⟨_,N,_,h⟩ := Bare.enough A _ u pos
  refine ⟨max 4096 N,fun l high start => ?_⟩
  obtain ⟨size,lower⟩ := max_le_iff.mp high
  obtain ⟨t,two,_,early,clock,pay⟩ := h l lower
  obtain ⟨v,run⟩ := start
  have room := ((Bare.increasing A l).monotone two).trans clock
  have money : (Bare.price A u p*((Shore.page A l).length+2+1))^2≤(Shore.page A l).length^3 :=
    (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (by omega)) 2).trans pay
  obtain ⟨B,y,w,len,only,_,real,all⟩ :=
    pivot_at A l rep early run (by decide) room money (belongs A l 0 (by decide))
  have last : Fault (Shore.page A l) B.encode y := by
    refine ⟨w.2,len,fun r _ => ?_⟩
    rw [Migrate.demand_iff,Migrate.On];exact only r
  have present (b : Bool) : time A l b∈Bare.returnTimes A l 2 :=
    belongs A l _ (by cases b <;> decide)
  choose site C r data using fun b => all _ (present b)
  have order (b : Bool) : time A l b<endAt A l := by
    have := successive A l
    cases b <;> omega
  refine ⟨⟨C,r,B,y,⟨size,fun b => (data b).1.1,fun b => (data b).2,fun b => event A (data b).1,
    real,last,w.1,order⟩,fun b => ⟨site b,(data b).1.2.1⟩,?_⟩⟩
  intro e
  obtain ⟨_,_,_,a⟩ := (data false).1.2.2.2.2
  obtain ⟨_,_,_,b⟩ := (data true).1.2.2.2.2
  rw [e] at a
  have same := (Trial.closure.inj (Option.some.inj (a.symm.trans b))).1
  have := (successive A l).1
  omega

end
end CoastlineQ.Own.Cube.Ticks
#print axioms CoastlineQ.Own.Cube.Ticks.same_clock
#print axioms CoastlineQ.Own.Cube.Ticks.make
