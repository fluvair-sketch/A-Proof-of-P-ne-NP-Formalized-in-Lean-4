import PanelCorner

/-! Deforming two valuations at once can temporarily violate an implication. Interpolate its source before its target. This order is used by the proof of a homotopy, never required of a decision algorithm. -/
namespace KnotRoundTrip.Next.Shore.Panel
open Complexity Complexity.SAT
open scoped Classical
noncomputable section
variable {n m : ℕ}

namespace Geo
open unitInterval
open scoped ContinuousMap
variable {L : Layout n m} {H : Sheet n} {e : Test n} {s : Bool}
    {p q : Space n m} {u v : Port n m}

def clip (t : ℝ) := max 0 (min 1 t)
theorem bottom {t : ℝ} (h : t≤0) : clip t=0 :=
  max_eq_left ((min_le_right _ _).trans h)
theorem top {t : ℝ} (h : 1≤t) : clip t=1 := by
  rw [clip,min_eq_left h,max_eq_right zero_le_one]
theorem bounds (t : ℝ) : 0≤clip t ∧ clip t≤1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩
theorem rise {t : ℝ} (h : clip t≠0) : 0<t := lt_of_not_ge fun k => h (bottom k)

def grade : Port n m → ℝ
  | .inl _ => 4
  | .inr (.inl i) => if 8 ≤ i.val then 0 else if i.val=7 then 2 else 1
  | .inr (.inr (k,_,_)) => if k=2 then 3 else 1
theorem levels (w : Port n m) : 0≤grade w ∧ grade w≤4 := by
  rcases w with i|i|⟨k,j,r⟩ <;> simp only [grade] <;> (try split_ifs) <;> norm_num

def mix (t x y : ℝ) := (1-t)*x+t*y
theorem mix_diag (t x : ℝ) : mix t x x=x := by unfold mix;ring
theorem mix_left (x y : ℝ) : mix 0 x y=x := by simp [mix]
theorem mix_right (x y : ℝ) : mix 1 x y=y := by simp [mix]
theorem mix_pos {t x y : ℝ} (h : 0≤t ∧ t≤1) (a : 0≤x) (b : 0≤y) :
    0≤mix t x y := add_nonneg (mul_nonneg (sub_nonneg.mpr h.2) a) (mul_nonneg h.1 b)
theorem mix_le {t x y : ℝ} (h : 0≤t ∧ t≤1) (a : x≤1) (b : y≤1) : mix t x y≤1 :=
  (add_le_add (mul_le_mul_of_nonneg_left a (sub_nonneg.mpr h.2))
    (mul_le_mul_of_nonneg_left b h.1)).trans (mix_diag _ _).le

def blend (p q : Space n m) (t : I) : Space n m :=
  fun i => mix (clip (5*t.val-grade i)) (p i) (q i)
theorem starts (p q : Space n m) : blend p q 0=p := by
  funext i
  rw [blend,bottom,mix_left]
  simp [(levels i).1]
theorem ends (p q : Space n m) : blend p q 1=q := by
  funext i
  rw [blend,top,mix_right]
  change 1 ≤ 5*(1:ℝ)-grade i
  linarith [(levels i).2]
theorem hold {r : ℝ} (a : p u=r) (b : q u=r) (t : I) : blend p q t u=r := by
  rw [blend,a,b,mix_diag]
def respects (p q : Space n m) := ∀ i, p i=0 → q i=0
theorem before (g : respects p q) (t : I) : respects p (blend p q t) :=
  fun _ h => hold h (g _ h) t
theorem rule (a : arrow p u v) (b : arrow q u v) (g : respects p q)
    (delta : grade u+1≤grade v) (t : I) : arrow (blend p q t) u v := by
  intro h
  have e : p v=1 := a (fun z => h (before g t _ z))
  rcases le_total (5*t.val) (grade v) with j|j
  · rw [blend,bottom (sub_nonpos.mpr j),mix_left,e]
  have y : blend p q t u=q u := by rw [blend,top (by linarith),mix_right]
  exact hold e (b (y ▸ h)) t

theorem stays (a : p∈body L H e s) (b : q∈body L H e s) (g : respects p q)
    (f : ∃ j, p (flag j)=1 ∧ q (flag j)=1) (t : I) : blend p q t∈body L H e s := by
  obtain ⟨A,B,_⟩ := inspect a
  have D := (inspect b).1
  have z := before g t
  refine sufficient (fun k => ⟨mix_pos (bounds _) (a.1 k).1 (b.1 k).1,
    mix_le (bounds _) (a.1 k).2 (b.1 k).2⟩)
    ⟨hold a.2.1.1 b.2.1.1 t,hold a.2.1.2.1 b.2.1.2.1 t,
      fun j i => hold (a.2.1.2.2.1 j i) (b.2.1.2.2.1 j i) t,
      fun j i => hold (a.2.1.2.2.2 j i) (b.2.1.2.2.2 j i) t⟩
    ⟨?_,?_,?_,?_⟩ ⟨fun h => z _ (B.1 (mt (z _) h)),fun h => z _ (B.2.1 (mt (z _) h)),
      fun i d r => B.2.2 i d fun j => mt (z _) (r j)⟩ ?_
  · intro j
    exact rule (A.1 j) (D.1 j) g (by fin_cases j <;> norm_num [grade,arm,flag,bit]) t
  · intro l; exact rule (A.2.1 l) (D.2.1 l) g (by norm_num [grade,bit]) t
  · intro j
    exact rule (A.2.2.1 j) (D.2.2.1 j) g
      (by fin_cases j <;> norm_num [grade,feed,bit,via,bank]) t
  · intro j i h
    exact rule (A.2.2.2 j i h) (D.2.2.2 j i h) g (by norm_num [grade,via,bank,data]) t
  obtain ⟨j,r,d⟩ := f
  exact ⟨j,hold r d t⟩

theorem blend_c {X : Type} [TopologicalSpace X] {a b : X → Space n m} {t : X → I}
    (A : Continuous a) (B : Continuous b) (T : Continuous t) :
    Continuous (fun x => blend (a x) (b x) (t x)) := by
  apply continuous_pi
  intro i
  unfold blend mix clip
  fun_prop

end Geo

end
end KnotRoundTrip.Next.Shore.Panel
