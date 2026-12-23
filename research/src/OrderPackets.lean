import OrderControl

/-! One and the same packet at EVERY native address. This specifies
the actual returned words, including negative answers. Formula
construction and the outer call use just the full public board. -/
namespace KnotRoundTrip.Next.Spot.Ordered
open Complexity Complexity.SAT BarrierRoundTrip
open Elevator.Middle (W)
open Thread (best)
open BarrierRoundTrip.Positive (pack validPacket yes all_by_max)
open Positive.Lap (RunsOn)
open scoped Classical
noncomputable section

def offer (H : W → W) (z : W) := pack (pairSnd z) (H (pairFst z))
def reply (H : W → W) (z : W) :=
  if validPacket (pairFst z) (pairSnd z) (offer H z) then offer H z else []
def center (H : W → W) (z : W) := reply H (pair (code false (pairFst z)) (pairSnd z))

variable {D : W → Prop} {H : W → W}

theorem fp (p : H∈FP) : reply H∈FP ∧ center H∈FP := by
  have t : offer H∈FP := Positive.pack_fp pairSnd_mem_FP (mem_FP_comp pairFst_mem_FP p)
  have f : reply H∈FP :=
    (Positive.valid_fp pairFst_mem_FP pairSnd_mem_FP t).ite_mem_FP t (constFn_mem_FP [])
  have c := mem_FP_comp
    (mem_FP_pair (mem_FP_comp pairFst_mem_FP (quick false)) pairSnd_mem_FP) f
  exact ⟨f,c⟩

theorem runs (p : H∈FP) (m : ∀ x, D x → best x (H x)) : RunsOn D (reply H) := by
  refine Positive.Lap.timed (fp p).1 ⟨?_,?_⟩
  · intro x a
    simp only [reply,pairFst_pair,pairSnd_pair]
    split
    · intro _;assumption
    exact fun n => (n rfl).elim
  intro x dx a h
  have t := all_by_max (m x dx) h
  simp only [reply,offer,pairFst_pair,pairSnd_pair,ite_eq_left t.1]
  exact t

theorem spec {x : W} (p : best x (H x)) (a : W) :
    reply H (pair x a)=if yes x a then pack a (H x) else [] := by
  have eq : validPacket x a (pack a (H x)) ↔ yes x a :=
    ⟨fun t => (Positive.projection _ _).mp ⟨_,t⟩,fun t => (all_by_max p t).1⟩
  simp only [reply,offer,pairFst_pair,pairSnd_pair,eq]

/-- The second call reads z and the submitted address, without an
old board and even without a chart-selection bit. -/
theorem coincide {z : W} (t : on z)
    (p : ∀ d, best (code d z) (H (code d z))) (a : W) (d : Bool) :
    center H (pair z a)=reply H (pair (code d z) a) := by
  rw [center,pairFst_pair,pairSnd_pair]
  cases d
  · rfl
  have same := (Thread.max_unique _).unique (same_best t (p false)).1 (p true)
  rw [spec (p false),spec (p true),same]
  simp only [all_inputs t]

def family (x : W) := ∃ w d, x=code d (Free.board w)
theorem control : RunsOn family (reply crown) :=
  runs crown_fp (by rintro _ ⟨w,d,rfl⟩;exact valid_both d w)

theorem correct (w : W) (d : Bool) (a : W) :
    let z := Free.board w
    let x := code d z
    ((center crown (pair z a)=[]) ↔ ¬yes x a) ∧
    (yes x a → Positive.exhaustive x a (center crown (pair z a))) := by
  let z := Free.board w
  let x := code d z
  have h : family x := ⟨w,d,rfl⟩
  have e := coincide (Free.yes w) (fun i => valid_both i w) a d
  dsimp only
  rw [e]
  exact ⟨Positive.Lap.reject_iff control.2.1 h a,control.2.1.2 x h a⟩

theorem uniform_if (e : P=NP) :
    ∃ H∈FP, RunsOn (fun _ => True) (reply H) ∧ center H∈FP ∧
    ∀ z, on z → ∀ a d, center H (pair z a)=reply H (pair (code d z) a) := by
  obtain ⟨F,p,u⟩ := BarrierRoundTrip.Boundary.selector_iff.mpr e
  have t (x) := (BarrierRoundTrip.Boundary.one_word _ _).mp (u x)
  exact ⟨F,p,runs p (fun x _ => t x),(fp p).2,
    fun _ y => coincide y (fun _ => t _)⟩

end
end KnotRoundTrip.Next.Spot.Ordered
