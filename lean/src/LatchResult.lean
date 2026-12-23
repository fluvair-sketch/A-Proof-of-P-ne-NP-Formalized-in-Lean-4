import LatchRun

/-! Endpoint of the linked experiment. The correct public gate and
one which always refuses the anchor are available on the same
ordinary inputs. A real answer error is measured in the original
price. Only the correct one has no forced additional term at all. -/
namespace KnotRoundTrip.Next.Latch
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Thread (candidate best ports Built Public)
open Flags (Graph startAt site wire)
open Spot.Free (board)
open Seam (post endAt)
open Shores (span payload)
open Chambers (width vertex trim)
open Chambers.Geo (Space cube corner)
open unitInterval
open scoped Classical ContinuousMap
noncomputable section
variable {G : Graph} {d : Bool} {w z x v : W} {a b : TotalAssignment} {i j : ℕ}
open Register (Gate exactSecond)
open Plain (price sound discarded)
open Fence (Row panel)
variable {g : W → W} {D : Gate} {m : ℕ} {u v' : Row m}

open PNP.ClockBridge PNP.TriangleSimulation
open Elevator.Horizontal (stopped)
open Elevator.Middle (asks rawQuestion)
def noisy : Gate := repair (fun _ _ => true)
theorem cheap : Public noisy := public_repair (D:=fun _ _ => true) (FPPred.const (true=true))

theorem accurate (b : ∀ y, Built y (g y)) : reliable g exactGate :=
  fun _ _ => (perfect (b _)).1

theorem switch (b : ∀ y, Built y (g y)) (l : 0<m) (u v : Row m) :
    let z := panel u v
    (∀ d, best (emit d z) (key z) ↔ u=v) ∧
    (critical z 0 ↔ u=v) ∧
    (z∈query exactGate ↔ u=v) ∧
    ¬missed exactGate z ∧
    (missed noisy z ↔ u≠v) ∧
    (∀ d, let x := emit d z
      sound x (g x) (noisy z) ∧ price x (g x) (noisy z)=(if u=v then 1 else 3) ∧
      discarded x (g x) (noisy z)=(if u=v then ∅ else {key z}) ∧
      price x (g x) (exactGate z)=1 ∧ exactSecond x (g x) (exactGate z)) ∧
    (u≠v → ErrorAt g noisy z) := by
  let z := panel u v
  have t := panel_test l u v
  have f (d) : best (emit d z) (key z) ↔ u=v :=
    (signal_at _ d).trans (Fence.compare l u v)
  have h : z∈query exactGate ↔ u=v := decide_eq_true_iff.trans ((characteristic (Flags.entry _)).trans t)
  have n : z∈problem noisy := ⟨Flags.entry _,decide_eq_true (.inr ⟨⟨Flags.entry _,rfl⟩,rfl⟩)⟩
  have v0 : missed noisy z ↔ u≠v := (and_iff_right n).trans (not_congr t)
  have u0 : missed (fun _ _ => true) z ↔ u≠v :=
    (and_iff_right (show z∈problem (fun _ _ => true) from ⟨Flags.entry _,rfl⟩)).trans (not_congr t)
  have a : reliable g noisy := fun _ _ => (pin (b _) (fun _ _ => true)).1
  refine ⟨f,((named _ false).1.symm.trans (f false)),h,
    fun e => e.2 (t.mpr (h.mp e.1.2)),v0,fun d => ?_,fun p => witnessed b a (v0.mpr p)⟩
  obtain ⟨r,s,q⟩ := pin (b (emit d z)) (fun _ _ => true)
  have k := (perfect (b (emit d z))).2
  refine ⟨r,?_,?_,k⟩
  · change price (emit d z) _ (repair _ z) = _
    by_cases g : u=v
    · rw [ite_eq_left g,q,ite_eq_right (mt u0.mp (not_not.mpr g))]
    rw [ite_eq_right g,q,ite_eq_left (u0.mpr g)]
  change discarded (emit d z) _ (repair _ z) = _
  by_cases g : u=v
  · rw [ite_eq_left g,s,ite_eq_right (mt u0.mp (not_not.mpr g))]
  rw [ite_eq_right g,s,ite_eq_left (u0.mpr g)]

theorem level (b : ∀ y, Built y (g y)) :
    problem exactGate=Fence.problem ∧ problem exactGate∈P ∧
      (∀ n (M : TM n) T (d : ℕ), BigO T (·^d) → M.DecidesInTime (problem exactGate) T →
        ∀ e : ℕ, ∃ K, ∀ m≥K, ∃ u : Row m, let z := panel u u
          (∀ d, price (emit d z) (g (emit d z)) (exactGate z)=1) ∧
          critical z 0 ∧ (∀ y, critical z y → y=0) ∧
          (∃ t, stopped M z t ∧ 14*m^2<(Multiple.constant M+1)*Fence.areaAt M z t ∧
            (Fence.bill M z t)^e<Fence.excess z)) := by
  have j : problem exactGate=Fence.problem := (no_error b (accurate b)).mp (by
    intro z h
    exact h.2 ((characteristic h.1.1).mp (of_decide_eq_true h.1.2)))
  refine ⟨j,problem_fp perfect_fp,fun n M T d f r e => ?_⟩
  rw [j] at r
  obtain ⟨a,_,h⟩ := Fence.joint.2
  obtain ⟨k,t⟩ := h n M T d f r e
  refine ⟨k+1,fun m p => ⟨a m,?_⟩⟩
  obtain ⟨_,_,_,⟨i,s⟩,v⟩ := t m (by omega)
  exact ⟨fun _ => (perfect (b _)).2.1,((switch b (by omega : 0<m) (a m) (a m)).2.1).mpr rfl,
    fun _ q => (((geometry _).1 _).mp q).2,i,s,v _ s⟩

theorem complete :
    NPComplete Elevator.Middle.original ∧ Elevator.Middle.language∈P ∧
    (Elevator.Middle.compress∈FP ↔ P=NP) ∧
    (∀ d, emit d∈FP ∧ (∀ z, (print d z).Is3CNF) ∧
      ∀ q t, rawQuestion q t ↔ emit d (Elevator.Middle.compress (pair q t))∈ThreeSAT.language) ∧
    Public exactGate ∧ Public noisy ∧ top∈FP ∧ solve∈FP ∧
    (∀ z a d, (emit d z∈ThreeSAT.language ↔ asks z) ∧ best (emit d z) (top z) ∧
      (solve (pair z a)=[] ↔ ¬Positive.yes (emit d z) a) ∧
      (Positive.yes (emit d z) a → Positive.exhaustive (emit d z) a (solve (pair z a)))) ∧
    (∃ g∈FP, (∀ y, Built y (g y)) ∧ reliable g exactGate ∧ reliable g noisy ∧
      (∀ z d, let x := emit d z
        price x (g x) (exactGate z)=1 ∧ exactSecond x (g x) (exactGate z))) ∧
    (∀ (w : W), let z := board w
      (∀ b, Elevator.Middle.compress (Residue.blind b w)=z) ∧
      (∀ f : W → W, ¬∀ b, ThreeSAT.Witness (Elevator.Middle.oldForm b).encode
       (f (Elevator.Middle.compress (Residue.blind b w)))) ∧
      (∀ y, critical z y ↔ key z=top z ∧ y=0) ∧
      (∀ d, candidate (emit d z) (key z) ∧ (best (emit d z) (key z) ↔ critical z 0)) ∧
      ContractibleSpace ↥(cube (print true z))) := by
  obtain ⟨l,p,h,_⟩ := Elevator.Middle.independent_result
  obtain ⟨g,f,b⟩ := Thread.build
  refine ⟨l,p,h,fun d => ⟨compiler d,exact_three d,fun q t => original q t d⟩,
    perfect_fp,cheap,top_fp,fast_solve,fun z a d => ⟨accepts z d,best_all d z,result z a d⟩,
    ⟨g,f,b,accurate b,fun _ _ => (pin (b _) (fun _ _ => true)).1,
      fun _ _ => (perfect (b _)).2⟩,fun w =>
      ⟨fun i => (Residue.independent i w).1,Elevator.Middle.cannot_restore _,
        fun y => ?_,fun d => ⟨(honest w d).1,(named w d).1⟩,(geometry w).2.2.1⟩⟩
  rw [(geometry w).1,(named w false).2.1,global,Fence.answer,and_iff_right (Flags.entry _)]
end
end KnotRoundTrip.Next.Latch
