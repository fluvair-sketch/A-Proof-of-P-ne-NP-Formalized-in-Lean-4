import CalibrateAdaptive

/-! Characterization without a complexity restriction. A pending
semantic bit can force a real loss exactly when two compatible
histories demand different phases. Input-dependent controllers
can inspect the complete middle board and remember the entire past. -/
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

variable {S V : Type} (A : Device S V) (n : ℕ)
def hidden := ∃ s i, i<n ∧ uncertain A s i
def readable := ∃ f : ℕ → V → Bool, ∀ s i, i<n → f i (A.view s i)=A.next s i

theorem visible : readable A n ↔ ¬hidden A n := by
  constructor
  · rintro ⟨f,u⟩ ⟨s,i,t,r,e,j⟩
    exact j ((u r i t).symm.trans ((congrArg (f i) e).trans (u s i t)))
  intro h
  refine ⟨fun i y => decide (∃ r, A.view r i=y ∧ A.next r i=true),fun s i t => ?_⟩
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_iff]
  refine ⟨?_,fun e => ⟨s,rfl,e⟩⟩
  rintro ⟨r,v,p⟩
  exact Classical.byContradiction (fun q => h ⟨s,i,t,r,v,fun k => q (k.symm.trans p)⟩)

def perfect (g : W → W) (w : W) (R : Rule V) :=
  robust g w n A R ∧ ∀ s i, i<n →
    let z := panel w
    let x := stage z (A.next s i)
    price x (g x) (R z i (A.view s i))=1

theorem exact_when (b : ∀ y, Built y (g y)) (w : W) (v : readable A n) :
    ∃ R : Rule V, perfect A n g w R := by
  obtain ⟨f,u⟩ := v
  let R : Rule V := fun z i y a => decide (best (stage z (f i y)) a)
  have a (s : S) (i : ℕ) (t : i<n) :
      let z := panel w
      let x := stage z (A.next s i)
      sound x (g x) (R z i (A.view s i)) ∧ price x (g x) (R z i (A.view s i))=1 := by
    simp only [R,u s i t]
    apply (Plain.tight (b _) _).mpr
    intro _ _
    rw [Thread.marked]
    exact decide_eq_decide.mpr (Thread.missing (b _) _).symm
  exact ⟨R,fun s i t => (a s i t).1,fun s i t => (a s i t).2⟩

theorem real_failure (b : ∀ y, Built y (g y)) (u : w∈SAT.language) (h : hidden A n)
    (R : Rule V) (q : robust g w n A R) :
    ∃ s i, i<n ∧ rejection g w A R s i := by
  obtain ⟨s,i,t,r,e,v⟩ := h
  cases p : A.next s i
  · have a : A.next r i=true := Bool.eq_true_of_not_eq_false (fun m => v (m.trans p.symm))
    exact ⟨r,i,t,unavoidable b u q t a ⟨s,e.symm,v.symm⟩⟩
  exact ⟨s,i,t,unavoidable b u q t p ⟨r,e,v⟩⟩

theorem boundary (b : ∀ y, Built y (g y)) (u : w∈SAT.language) :
    (hidden A n ↔ ∀ R : Rule V, robust g w n A R → ∃ s i, i<n ∧ rejection g w A R s i) ∧
    (readable A n ↔ ∃ R : Rule V, perfect A n g w R) := by
  have f (R : Rule V) (p : perfect A n g w R) (s : S) (i : ℕ) (l : i<n) :
      ¬rejection g w A R s i := by
    intro t
    have b0 := p.2 s i l
    simp only [stage,t.1,ite_true] at b0
    exact (by decide : ¬(3:ℕ)≤1) (t.2.2.2.1.trans_eq b0)
  constructor
  · refine ⟨real_failure A n b u,fun h => Classical.byContradiction fun t => ?_⟩
    obtain ⟨R,p⟩ := exact_when A n b w ((visible A n).mpr t)
    obtain ⟨s,i,l,g⟩ := h R p.1
    exact f R p s i l g
  refine ⟨exact_when A n b w,?_⟩
  rintro ⟨R,p⟩
  apply (visible A n).mpr
  intro h
  obtain ⟨s,i,l,t⟩ := real_failure A n b u h R p.1
  exact f R p s i l t

/-- One seed works at all rounds against *all* observers for the
fixed action law. No delayed information is ever passed to an
ordinary SAT implementation by this theorem. -/
theorem universal_seed (b : ∀ y, Built y (g y)) (u : w∈SAT.language) (F : Action) :
    ∃ s : Seed n, let A := plant n (panel w) F
      (∀ i<n, A.next s i=true) ∧
      (∀ R : Rule W, robust g w n A R → ∀ i<n, rejection g w A R s i) ∧
      (∀ t, n≤t → ¬uncertain A s t) := by
  let B := plant n (panel w) F
  have h := immutable n (panel w) F
  obtain ⟨s,q⟩ := all_patterns B h (fun _ => true)
  have t (i) (l : i<n) : B.next s i=true := congrFun q ⟨i,l⟩
  exact ⟨s,t,fun _ r i v => unavoidable b u r v (t _ v) (h _ _ v),exhaust s _ _⟩

/-- All decisions at the same visible input agree indefinitely for
any deterministic process initialized from that input alone. -/
def trajectory {Q : Type} (beginAt : W → Q) (step : W → ℕ → Q → Q) (z : W) : ℕ → Q
  | 0 => beginAt z
  | i+1 => step z i (trajectory beginAt step z i)

theorem blind {Q : Type} (beginAt : W → Q) (step : W → ℕ → Q → Q)
    (s r w : W) (t : ℕ) :
    trajectory beginAt step (Elevator.Middle.compress (raw s w)) t=
    trajectory beginAt step (Elevator.Middle.compress (raw r w)) t := by
  rw [indistinguishable,indistinguishable]
theorem no_public_phase (m : ℕ) (w : W) (F : Action) (t : ℕ) (h : t<m) (s : Seed m) :
    let B := plant m (panel w) F
    ¬∃ f : W → W → Bool, ∀ r : Seed m, B.view r t=B.view s t →
      f (Elevator.Middle.compress (raw (List.ofFn r) w)) (B.view r t)=B.next r t := by
  intro B
  rintro ⟨f,p⟩
  apply (recoverable _ _ _).mpr _ (immutable m (panel w) F s t h)
  exact ⟨f (panel w),fun r e => by simpa only [indistinguishable] using p r e⟩
end
end KnotRoundTrip.Next.Calibration
