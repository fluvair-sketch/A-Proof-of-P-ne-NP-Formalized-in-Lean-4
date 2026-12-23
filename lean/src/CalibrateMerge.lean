import CalibrateSlice

/-! Merge any polynomially indexed collection of reliable trials,
including replies computed from scratch by replaying a complete
adaptive prefix. The index count, evaluator and bounds are uniform.
One persistent miss suffices; their number is not assumed. -/
namespace KnotRoundTrip.Next.Calibration
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Thread (candidate best Built Public ports)
open Plain (price sound discarded)
open Register (Gate exactSecond)
open NameSwap (panel)
open Spot (on)
open scoped Classical
noncomputable section
variable {w z x y a : W} {D E : Gate} {g : W → W}

structure Plan (g : W → W) where
  steps : W → ℕ
  bound : UnaryFn steps
  active : ∀ z, 0<steps z
  reply : ℕ → Gate
  run : FPPred (fun r => reply (pairSnd r).length (pairFst (pairFst r)) (pairSnd (pairFst r))=true)
  valid : ∀ w, ∀ i < steps (panel w),
    sound (cold (panel w)) (g (cold (panel w))) (reply i (panel w))

def merge (p : Plan g) : Gate := fun z a => decide (∀ i<p.steps z, p.reply i z a=true)

theorem affordable (p : Plan g) : Public (merge p) := by
  refine (FPPred.forall_lt (p.bound.comp pairFst_mem_FP) p.run).of_iff fun z => ?_
  simp only [merge,pairFst_pair,pairSnd_pair,List.length_replicate,decide_eq_true_iff]

theorem joint (p : Plan g) : safe g (merge p) := by
  intro w
  change sound (cold (panel w)) (g (cold (panel w))) (merge p (panel w))
  intro a l t
  have n := of_decide_eq_false t
  by_contra u
  exact n fun i h => Bool.eq_true_of_not_eq_false (fun e => u (p.valid w i h a l e))

theorem singleton (u : Public E) (s : safe g E) : ∃ p : Plan g, merge p=E := by
  let p : Plan g := ⟨fun _ => 1,UnaryFn.const _,fun _ => Nat.one_pos,fun _ => E,
    u.comp pairFst_mem_FP,fun w _ _ => s w⟩
  refine ⟨p,?_⟩
  funext z a
  apply Bool.eq_iff_iff.mpr
  rw [merge,decide_eq_true_iff]
  exact ⟨fun m => m 0 Nat.one_pos,fun t _ _ => t⟩

theorem persists (b : ∀ t, Built t (g t)) (p : Plan g) (w : W) :
    loss g (merge p) (panel w) ↔ ∀ i < p.steps (panel w), loss g (p.reply i) (panel w) := by
  have f (E : Gate) : loss g E (panel w) ↔ E (panel w) (tag (panel w))=true ∧ w∈SAT.language :=
    forgotten b E w
  simp only [f,merge,decide_eq_true_iff]
  exact ⟨fun h i r => ⟨h.1 i r,h.2⟩,fun t => ⟨fun i r => (t i r).1,
    (t 0 (p.active _)).2⟩⟩

def residual (g : W → W) (p : Plan g) : Language :=
  {w | w∈ThreeSAT.Syntax.language ∧ ∀ i < p.steps (panel w), loss g (p.reply i) (panel w)}
theorem residual_eq (b : ∀ t, Built t (g t)) (p : Plan g) :
    residual g p=rest g (merge p) :=
  Set.ext (fun _ => and_congr_right fun _ => (persists b p _).symm)

theorem certificate (b : ∀ t, Built t (g t)) (u : initial g D) (p : Plan g) {w : W}
    (h : w∈residual g p) :
    w∈ThreeSAT.language ∧
    (let z := panel w
     Elevator.Screen.minimum (Elevator.Screen.base w)=1 ∧
     Spot.exceptional true z 0 ∧
     ThreeSAT.Witness (cold z) (Shores.payload (tag z)) ∧
     ∀ i < p.steps z, ¬changed D (p.reply i) z ∧
       3≤price (cold z) (g (cold z)) (p.reply i z) ∧ ¬exactSecond (cold z) (g (cold z)) (p.reply i z)) := by
  let z := panel w
  have m := (persists b p w).mpr h.2
  have a := ((forgotten b _ w).mp m).2
  have e := (Spot.identified true z 0).mpr ⟨rfl,(Spot.panel_on w).mpr a⟩
  have r : Elevator.Screen.minimum (Elevator.Screen.base w)=1 :=
    (Elevator.Screen.exact_price _).trans (ite_eq_left ((Elevator.Screen.holds _).mpr a))
  refine ⟨?_,r,e,?_,fun i t => ?_⟩
  · rw [ThreeSAT.language_eq_cnfsat_inter_syntax];exact ⟨a,h.1⟩
  · rw [(present w).2.2.2.2];exact (present w).2.1
  let y := cold z
  have f := ((forgotten b _ w).mp (h.2 i t)).1
  have k := (Turn.folded (d:=p.reply i z) (b y)).2.2.2.1.mpr ⟨_,h.2 i t⟩
  refine ⟨fun n => n ((before b u _).trans f.symm),k,fun j => ?_⟩
  have j1 := ((Plain.tight (b y) _).mpr ((Register.characterization _ _ _).mp j)).2
  exact (by decide : ¬(3:ℕ)≤1) (k.trans_eq j1)

theorem outcome (b : ∀ t, Built t (g t)) :
    (∀ p : Plan g, (residual g p=∅ ∨ NPComplete (residual g p)) ∧
      (residual g p∈P ↔ P=NP)) ∧
    ((∀ p : Plan g, (residual g p).Nonempty) ↔ PNP.ArithmeticTransfer.SourceTransfer) := by
  refine ⟨fun p => ?_,?_⟩
  · rw [residual_eq b]
    exact (dichotomy b (affordable p) (joint p)).2
  rw [←qualitative b]
  constructor
  · intro h E u s
    obtain ⟨p,t⟩ := singleton u s
    have v := h p
    rw [residual_eq b,t] at v
    exact v
  intro h p
  rw [residual_eq b]
  exact h _ (affordable p) (joint p)
end
end KnotRoundTrip.Next.Calibration
