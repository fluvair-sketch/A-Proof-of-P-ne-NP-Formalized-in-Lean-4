import TurnMotion

/-! The word gives the binary time slot from the root down. At
a dyadic boundary either adjacent block gives the same position. -/
namespace KnotRoundTrip.Next.Turns
open Complexity Complexity.SAT BarrierRoundTrip Finset
open Stars (W)
open Shores (span SAT3)
open Spot.Ordered (code)
open B2 (Diagram)
open Expo (widthSet)
open unitInterval
open scoped Classical
noncomputable section
variable {w x v : W} {n : ℕ} {p : W → Bool}

def halve (b : Bool) (t : I) : I :=
  ⟨((if b then 1 else 0)+(t:ℝ))/2,by
    have a := t.2.1
    have e := t.2.2
    cases b <;> norm_num <;> constructor <;> linarith⟩
def locate : W → I → I
  | [],t => t
  | b::s,t => halve b (locate s t)

theorem length (a : W) (t : I) :
    (2:ℝ)^a.length*((locate a t:ℝ)-(locate a 0:ℝ))=(t:ℝ) := by
  induction a with
  | nil => simp [locate]
  | cons b a ih =>
    rw [List.length_cons,pow_succ,locate,locate]
    simp only [halve]
    convert ih using 1;ring

theorem piece (p q : Loop w) (b : Bool) (t : I) :
    (p.trans q) (halve b t)=(if b then q else p) t := by
  cases b
  · have h : (halve false t:ℝ)≤1/2 := by
      simp only [halve,ite_false,Bool.false_eq_true];linarith [t.2.2]
    rw [←_root_.Path.extend_apply _ (halve false t).2,_root_.Path.extend_trans_of_le_half _ _ h,
      show 2*(halve false t:ℝ)=(t:ℝ) by norm_num [halve];ring,_root_.Path.extend_apply _ t.2];rfl
  have h : 1/2≤(halve true t:ℝ) := by simp only [halve,ite_true];linarith [t.2.1]
  rw [←_root_.Path.extend_apply _ (halve true t).2,_root_.Path.extend_trans_of_half_le _ _ h,
    show 2*(halve true t:ℝ)-1=(t:ℝ) by norm_num [halve];ring,_root_.Path.extend_apply _ t.2];rfl

theorem local_value (w : W) (a : W) (p : W → Bool) (t : I) :
    circuit w a.length p (locate a t)=leaf w (p a) t := by
  induction a generalizing p with
  | nil => rfl
  | cons b a ih =>
    rw [List.length_cons,circuit,locate,piece]
    cases b
    · exact ih (side false p)
    exact ih (side true p)

end
end KnotRoundTrip.Next.Turns
