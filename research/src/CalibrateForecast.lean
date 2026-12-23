import CalibrateLimits

/-! Forecast the *actual* price of the next observation. The cost
uses Reverse.norm, the physical positive-candidate filter. No
continuity, affine model or computational restriction is assumed.
Predictions may change on every cycle and use the whole history. -/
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

variable {S V : Type} {A : Device S V} {n : ℕ}
def remembers (A : Device S V) :=
  ∀ s r t, A.view s t=A.view r t → ∀ i<t, A.view s i=A.view r i

theorem memory (n : ℕ) (z : W) (F : Action) : remembers (plant n z F) := by
  intro s r t e i p
  have q := congrArg (fun l => l.take i) e
  simpa only [plant,List.take_take,Nat.min_eq_left p.le] using q

theorem opposite [Nonempty S] (u : fresh A n) (m : remembers A)
    (f : ℕ → V → Bool) : ∃ s, ∀ i<n, f i (A.view s i)≠A.next s i := by
  suffices t : ∀ k≤n, ∃ s, ∀ i<k, f i (A.view s i)≠A.next s i from t n le_rfl
  intro k l
  induction k with
  | zero => exact ⟨Classical.arbitrary S,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ k ih =>
    obtain ⟨s,a⟩ := ih (by omega)
    by_cases e : f k (A.view s k)=A.next s k
    · obtain ⟨r,q,d⟩ := u s k l
      refine ⟨r,fun i h => ?_⟩
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ h) with h|rfl
      · rw [m _ _ _ q i h,A.reveals _ _ _ q _ h];exact a _ h
      rw [q,e];exact d.symm
    refine ⟨s,fun i h => ?_⟩
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ h) with h|rfl
    · exact a i h
    exact e

def amount (g : W → W) (z : W) (q : Bool) :=
  let x := stage z q
  price x (g x) (kept both z x)
theorem measurement (b : ∀ y, Built y (g y)) (u : w∈SAT.language) (q : Bool) :
    amount g (panel w) q = if q then 3 else 1 := by
  cases q
  · exact (pay b w).1
  exact (pay b w).2.1.trans (ite_eq_left u)

/-- The unknown amount is the last increment of a sum. Its whole
prefix is exactly known to the observer. -/
def past (g : W → W) (z : W) (A : Device S V) (s : S) (t : ℕ) :=
  ∑ i∈Finset.range t, amount g z (A.next s i)
theorem visible_past {s r : S} {t : ℕ} (e : A.view s t=A.view r t) :
    past g z A s t=past g z A r t := by
  apply Finset.sum_congr rfl
  intro i h;rw [A.reveals s r t e i (Finset.mem_range.mp h)]

theorem preceding (g : W → W) (z : W) (A : Device S V) :
    ∃ P : ℕ → V → ℕ, ∀ t s, P t (A.view s t)=past g z A s t := by
  let P := fun t v => if h : ∃ s, A.view s t=v then past g z A h.choose t else 0
  refine ⟨P,fun t s => ?_⟩
  have h : ∃ r, A.view r t=A.view s t := ⟨s,rfl⟩
  rw [show P t (A.view s t)=past g z A h.choose t from dite_eq_left h]
  exact visible_past h.choose_spec

abbrev forecast (V : Type) := W → ℕ → V → ℝ
def estimate (F : forecast V) (z : W) (A : Device S V) (s : S) (i : ℕ) :=
  F z i (A.view s i)

theorem persistent [Nonempty S] (b : ∀ y, Built y (g y)) (t : w∈SAT.language)
    (u : fresh A n) (m : remembers A) (F : forecast V) :
    ∃ s, ∀ i<n,
      (1:ℝ) ≤ |estimate F (panel w) A s i-(past g (panel w) A s (i+1):ℝ)| := by
  let z := panel w
  obtain ⟨P,h⟩ := preceding g z A
  let f := fun i v => decide ((P i v:ℝ)+2≤F z i v)
  obtain ⟨s,q⟩ := opposite u m f
  refine ⟨s,fun i l => ?_⟩
  have p := q i l
  unfold f at p
  rw [h] at p
  change (1:ℝ)≤|F z i (A.view s i)-(past g z A s (i+1):ℝ)|
  rw [past,Finset.sum_range_succ]
  change (1:ℝ)≤|F z i (A.view s i)-((past g z A s i+amount g z (A.next s i):ℕ):ℝ)|
  rw [Nat.cast_add,measurement b t]
  cases a : A.next s i
  · rw [a] at p
    have r := of_decide_eq_true (Bool.eq_true_of_not_eq_false p)
    simp only [Bool.false_eq_true,ite_false,Nat.cast_one]
    exact le_trans (by linarith : (1:ℝ) ≤ F z i (A.view s i)-((past g z A s i:ℝ)+1)) (le_abs_self _)
  rw [a] at p
  have r := of_decide_eq_false (Bool.eq_false_iff.mpr p)
  simp only [ite_true,Nat.cast_ofNat]
  exact le_trans (by linarith : (1:ℝ) ≤ -(F z i (A.view s i)-((past g z A s i:ℝ)+3))) (neg_le_abs _)

theorem midpoint (b : ∀ y, Built y (g y)) (t : w∈SAT.language) (A : Device S V) :
    ∃ F : forecast V, ∀ s i,
      |estimate F (panel w) A s i-(past g (panel w) A s (i+1):ℝ)|=1 := by
  obtain ⟨P,h⟩ := preceding g (panel w) A
  refine ⟨fun _ i v => (P i v:ℝ)+2,fun s i => ?_⟩
  rw [estimate,h,past,past,Finset.sum_range_succ,measurement b t,Nat.cast_add]
  cases A.next s i <;> simp <;> ring_nf <;> norm_num
end
end KnotRoundTrip.Next.Calibration
