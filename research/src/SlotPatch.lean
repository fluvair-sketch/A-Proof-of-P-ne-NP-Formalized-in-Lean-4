import SlotPrice
import LapAnswers

/-! Assignment of a continuous retraction at one address.
Existence costs no time hypothesis; choosing the correct one
uniformly from the current input is a separate problem. -/
namespace KnotRoundTrip.Next.SlotSpace
open Complexity BarrierRoundTrip Finset
open Elevator.Middle (W)
open unitInterval
open scoped Classical
noncomputable section
open Reverse (slots firstSet lastSet selected)
open Register (Gate)
open Thread (Public Built best)
open Plain (sound)
open BarrierRoundTrip.Positive (exhaustive sent)
open Together (Interval)

def map (keep : Bool) (z : ℂ) := if keep then z else fold z
def retracts (S T : Set ℂ) (f : ℂ → ℂ) :=
  T⊆S ∧ Continuous f ∧ Set.MapsTo f S T ∧ ∀ p∈T, f p=p

theorem keep (Z : Set ℂ) : retracts Z Z (map true) :=
  ⟨Set.Subset.rfl,continuous_id,fun _ t => t,fun _ _ => rfl⟩

theorem reduce : retracts oval upper (map false) :=
  ⟨Set.subset_union_left,retract⟩

theorem retraction {S T : Set ℂ} (h : S=T ∨ S = oval ∧ T=upper) :
    ∃ b, retracts S T (map b) := by
  rcases h with rfl|⟨rfl,rfl⟩
  · exact ⟨_,keep _⟩
  exact ⟨_,reduce⟩

theorem rigid (b : Bool) (e : Bool) :
    retracts oval (if b then oval else upper) (map e) ↔ e=b := by
  have mid : (⟨1/2,by constructor <;> norm_num⟩ : I)≠0 := by
    intro a;have t := congrArg Subtype.val a
    change (1:ℝ)/2=0 at t;linarith
  let t : I := ⟨1/2,by constructor <;> norm_num⟩
  have last : t≠1 := by
    intro a;have u := congrArg Subtype.val a
    change (1:ℝ)/2=1 at u;linarith
  let p := Spot.Ordered.Screen.arc false t
  have h : p∈oval := .inr ⟨_,rfl⟩
  have n : p∉upper := by
    rintro ⟨s,u⟩
    exact (separated.mp u).2.elim mid last
  cases b <;> cases e
  · exact iff_of_true reduce rfl
  · exact iff_of_false (fun f => n (f.2.2.1 h)) (by decide)
  · refine iff_of_false (fun f => ?_) (by decide)
    have eq : fold p=p := f.2.2.2 p h
    exact n (eq ▸ retract.2.1 h)
  exact iff_of_true (keep _) rfl

variable {x y z a : W} {D : Gate}

theorem available (c : Positive.compiled x y) (D : Gate) (a : W) :
    a∈firstSet D x → arcs (slots D x y true false) a = oval ∧
      arcs (slots D x y true true) a =
        if a∈lastSet D x then oval else upper := by
  intro h
  refine ⟨oval_at (by rw [owners c D _ _ rfl];exact h),?_⟩
  split
  · rename_i q;exact oval_at (by rwa [kept c])
  rename_i q
  have base := (fallback c D _).mpr h
  exact plain_at base (fun t => q ((kept c D) ▸ twice.mpr ⟨base,t⟩))

theorem choice (c : Positive.compiled x y) (D : Gate) (a : W)
    (h : a∈firstSet D x) (v : Bool) :
    retracts (arcs (slots D x y true false) a) (arcs (slots D x y true true) a)
      (map v) ↔ (v=true ↔ ¬best x a) := by
  obtain ⟨l,r⟩ := available c D a h
  rw [l,r]
  have t : a∈lastSet D x ↔ ¬best x a :=
    Reverse.last_mem.trans ((Reverse.active D x a).trans
      (and_iff_right (Reverse.first_mem.mp h)))
  by_cases j : a∈lastSet D x
  · rw [ite_eq_left j,←t]
    exact (rigid true v).trans (by simp [j])
  rw [ite_eq_right j,←t]
  exact (rigid false v).trans (by simp [j])

theorem clocks (c : Positive.compiled x y) (b : Built x z)
    (s : sound x z (D x)) {w : W} (t : exhaustive x a w) (n : ℕ) (T : Interval) :
    let o := blocked (slots D x y true false) (slots D x y true true) a
    (o ↔ ¬Positive.markedLaw (sent a w) n T.alarm T.stopwatch) ∧
    (o ↔ Positive.parity y a true=true) := by
  have k := (same_address c b s a).1.trans (Positive.Lap.failure_iff_best t n T).symm
  exact ⟨k,k.trans (Positive.Lap.failure_iff_k15 c t n T)⟩

end
end KnotRoundTrip.Next.SlotSpace
