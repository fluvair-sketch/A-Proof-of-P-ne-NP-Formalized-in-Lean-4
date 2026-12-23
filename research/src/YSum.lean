import YClosure
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! Arbitrary nonnegative, possibly unbounded, pointwise costs.
If a single uniform rule has finite total cost, no positive uniform
lower bound can hold. Attaining zero is a separate question. -/
namespace KnotRoundTrip.Next.FiberSpace
open Complexity BarrierRoundTrip
open Stars (W)
open Register (Gate)
open Thread (Public Built)
open Plain (sound)
open Jones.Laurent.Table (screen matching safety publicLookup)
open Filter Topology
open scoped Classical ENNReal
noncomputable section

variable {g : W → W} {D : Gate}

def patch (g : W → W) (D : Gate) (S : Finset W) : Gate :=
  fun x a => if x∈S then screen S g x a else D x a

theorem finite_test (S : Finset W) : FPPred (fun z => pairFst z∈S) := by
  induction S using Finset.induction_on with
  | empty => exact (FPPred.const False).of_iff fun _ => by simp
  | insert x S _ ih =>
    exact ((Board.eq_fp pairFst_mem_FP (constFn_mem_FP x)).or ih).of_iff fun _ =>
      by simp

theorem finite_patch (e : D∈fast g) (S : Finset W) : patch g D S∈fast g := by
  have on' := finite_test S
  have read : Public (screen S g) := publicLookup _
  refine ⟨?_,fun x => ?_⟩
  · apply ((on'.and read).or (on'.not.and e.1)).of_iff
    intro z
    by_cases t : pairFst z∈S <;> simp [patch,t]
  by_cases h : x∈S
  · have j : patch g D S x=screen S g x := by funext a;simp [patch,h]
    rw [j];exact safety S g _
  have j : patch g D S x=D x := by funext a;simp [patch,h]
  rw [j];exact e.2 x

abbrev Fee := W → (W → Bool) → ℝ≥0∞
def honors (g : W → W) (f : Fee) :=
  ∀ (x : W) (d : W → Bool), Plain.matching x (g x) d → f x d=0
def sharp (g : W → W) (f : Fee) :=
  ∀ (x : W) (d : W → Bool), sound x (g x) d → (f x d=0 ↔ Plain.matching x (g x) d)
def amount (f : Fee) (D : Gate) := ∑' x : W, f x (D x)
def achieved (g : W → W) (f : Fee) := amount f '' fast g
variable {f : Fee}

theorem tally (b : ∀ x, Built x (g x)) (ok : honors g f) (D : Gate) (S : Finset W) :
    amount f (patch g D S)=∑' x : {x // x∉S}, f x.val (D x.val) := by
  let q : Set W := {x | x∉S}
  change _=∑' x : q, (fun w : W => f w (D w)) x.val
  rw [amount,tsum_subtype q (fun w => f w (D w))]
  apply tsum_congr
  intro x
  by_cases m : x∈S
  · have e : patch g D S x=screen S g x := by funext a;simp [patch,m]
    rw [e,ok _ _ (matching b m),Set.indicator_of_notMem (by exact fun n => n m : x∉q)]
  have e : patch g D S x=D x := by funext a;simp [patch,m]
  rw [e,Set.indicator_of_mem (show x∈q from m)]

theorem small (b : ∀ x, Built x (g x)) (ok : honors g f)
    (p : D∈fast g) (finite : amount f D≠∞) :
    Tendsto (fun S : Finset W => amount f (patch g D S)) atTop (𝓝 0) ∧
    ∀ ε : ℝ≥0∞, 0<ε → ∃ D'∈fast g, amount f D'<ε := by
  have t : Tendsto (fun S : Finset W => amount f (patch g D S)) atTop (𝓝 0) := by
    simp_rw [tally b ok D]
    exact ENNReal.tendsto_tsum_compl_atTop_zero finite
  refine ⟨t,fun ε e => ?_⟩
  obtain ⟨S,a⟩ := (t.eventually (gt_mem_nhds e)).exists
  exact ⟨_,finite_patch p S,a⟩

theorem dichotomy (b : ∀ x, Built x (g x)) (ok : honors g f) :
    (∀ D∈fast g, amount f D=∞) ∨ IsGLB (achieved g f) 0 := by
  by_cases q : ∀ D∈fast g, amount f D=∞
  · exact Or.inl q
  push Not at q
  obtain ⟨D,p,h⟩ := q
  right
  refine ⟨fun _ _ => bot_le,fun ε lower => le_of_not_gt fun e => ?_⟩
  obtain ⟨a,v,j⟩ := (small b ok p h).2 ε e
  exact not_lt_of_ge (lower (Set.mem_image_of_mem _ v)) j

theorem attained (fp : g∈FP) (b : ∀ x, Built x (g x)) (v : sharp g f) :
    (0∈achieved g f ↔ P=NP) := by
  constructor
  · rintro ⟨d,⟨p,t⟩,h⟩
    have hit := ENNReal.tsum_eq_zero.mp h
    apply (Register.criterion fp b).mp
    exact ⟨d,p,fun x => (Register.characterization _ _ _).mpr
      ((v x _ (t x)).mp (hit x))⟩
  intro eq
  obtain ⟨d,p,r⟩ := (Register.criterion fp b).mpr eq
  have m x := (Register.characterization _ _ _).mp (r x)
  have s x := ((Plain.tight (b x) _).mpr (m x)).1
  exact ⟨d,⟨p,s⟩,ENNReal.tsum_eq_zero.mpr (fun x => (v x _ (s x)).mpr (m x))⟩

end
end KnotRoundTrip.Next.FiberSpace
