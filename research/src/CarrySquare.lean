import CarryBit
import CarryLaw
import CarrySwap

/-! Invertibility of every displayed operation is proved explicitly.
Gauge-invariance under a relabeling of the scratch bit is not
required separately: it follows from the one commutative square. -/
namespace KnotRoundTrip.Next.Coherence
open Complexity Complexity.SAT BarrierRoundTrip
open Elevator.Middle (W)
open Spot (wire forget k15)
open Spot.Ordered (code)
open scoped Classical
noncomputable section

def agrees (d : Bool) (f g : Op) :=
  ∀ z w, valid d z w → run f z (false::w)=run g z (false::w)
def square (d : Bool) (a b c e : Op) :=
  ∀ z t w, valid d z w → run b z (run a z (t::w))=run e z (run c z (t::w))

def respects {G : Type*} [Group G] (d : Bool) (V : Op → G) :=
  V stay=1 ∧
  (∀ {f g}, reversible d f → reversible d g → agrees d f g → V f=V g) ∧
  ∀ {a b c e}, reversible d a → reversible d b → reversible d c → reversible d e →
    square d a b c e → V b*V a=V e*V c

theorem by_bit (d) (f : Op) :
    agrees d (choice stay f) stay ∧ agrees d (choice f f) (choice f stay) ∧
    square d (choice f stay) blink blink (choice stay f) := by
  refine ⟨fun z w h => ?_,fun z w h => ?_,?_⟩
  · rw [use_choice,use_stay];simp [use_stay]
  · rw [use_choice,use_choice];rfl
  intro z b w h
  rw [use_choice,use_blink,use_blink,use_choice];cases b <;> rfl

theorem reversible_zero {G : Type*} [Group G] {V : Op → G}
    {d f} (v : respects d V) (h : iso d f) : V (choice f f)=1 := by
  obtain ⟨one,a,r⟩ := v
  have b := reversible_choice h (identity d)
  have c := reversible_choice (identity d) h
  have e := reversible_blink d
  obtain ⟨u,w,j⟩ := by_bit d f
  have x := a c (reversible_id _) u
  have y := r b e e c j
  rw [x,one,one_mul] at y
  rw [a (reversible_choice h h) b w]
  exact mul_left_cancel (y.trans (mul_one _).symm)

theorem actual_iso (d : Bool) : iso d (flip d) :=
  ⟨acts d,_,acts d,fun z w _ => twice d z w,fun z w _ => twice d z w⟩

theorem exact_block {d : Bool} {L : Label ℤ} (q : error d L 0) :
    ¬B2.swap (L false false (flip d)) := by
  have n := sharp q (acts d)
  have h : L false false (flip d)=0 := by simpa using n
  rw [h,B2.swap];decide

theorem toll {d : Bool} {L : Label ℤ} {δ : ℤ} (p : error d L δ)
    (e : L false false stay=0) (a : B2.swap (L false false (flip d))) :
    2≤δ ∧ 2*|L false false (flip d)|≤δ := by
  have t : eqRun d false (flip d) (flip d) stay :=
    fun z w _ => (twice d z w).trans (use_stay z w).symm
  have h := p (acts d) (acts d) (stay_ok d) t
  rw [e,zero_sub,abs_neg,←two_mul,abs_mul,abs_of_nonneg (by decide : (0:ℤ)≤2)] at h
  have n : L false false (flip d)≠0 := by
    intro u;rw [u] at a;exact (by unfold B2.swap;decide : ¬B2.swap 0) a
  exact ⟨by have m := abs_pos.mpr n;omega,h⟩

end
end KnotRoundTrip.Next.Coherence
