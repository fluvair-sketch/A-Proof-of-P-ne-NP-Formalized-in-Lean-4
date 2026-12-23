import SlotTensor

/-!
Three signed rows with coefficients summing to one. At variation
strictly below 3-4ε the largest coefficient must point to a row equal
to the target on EVERY coordinate, for arbitrary 0/1 tables. The
calibration and the real lattice error are tracked separately.
-/
namespace VerifierLift.Triple
noncomputable section
open scoped Classical
variable {U : Type} {a b c ε : ℝ} {q : ℕ}
def val (p : Prop) : ℝ := if p then 1 else 0
def variation (a b c : ℝ) := |a| + |b| + |c|
def error (q : ℕ) : ℝ := 1 / 2^q

def Meets (q : ℕ) (x y : ℝ) :=
  ∃ z : ℤ, |x - y - (2:ℝ)^q * z| ≤ error q

def Close (q : ℕ) (T X Y Z : Tensor Carrier (Choice U)) (a b c : ℝ) :=
  ∀ w i j, Meets q (T w i j) (a * X w i j + b * Y w i j + c * Z w i j)

def Near (ε : ℝ) (T X Y Z : U → Prop) (a b c : ℝ) :=
  ∀ u, |val (T u) - (a*val (X u) + b*val (Y u) + c*val (Z u))| ≤ ε

theorem small (hq : 3 ≤ q) : 0 < error q ∧ error q ≤ 1/8 := by
  have pow : (8:ℝ) ≤ 2^q := by
    exact (by norm_num : (8:ℝ) ≤ 2^3).trans (pow_le_pow_right₀ (by norm_num) hq)
  exact ⟨by unfold error; positivity, one_div_le_one_div_of_le (by norm_num) pow⟩

theorem abs_val (p : Prop) : |val p| ≤ 1 := by
  by_cases h : p <;> simp [val,h]

theorem part (p : Prop) (a : ℝ) : |a*val p| ≤ |a| := by
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_val _)

/-- At this cost, multiples of 2^q cannot disguise an off-diagonal bit. -/
theorem remove_lattice (hq : 3 ≤ q) (T X Y Z : Prop) (cheap : variation a b c ≤ 3)
    (h : Meets q (val T) (a*val X + b*val Y + c*val Z)) :
    |val T - (a*val X + b*val Y + c*val Z)| ≤ error q := by
  let y := a*val X + b*val Y + c*val Z
  have mass : |y| ≤ 3 := (abs_add_le _ _).trans
    ((add_le_add ((abs_add_le _ _).trans (add_le_add (part X a) (part Y b))) (part Z c)).trans cheap)
  obtain ⟨z,hz⟩ := h
  change |val T - y - (2:ℝ)^q * z| ≤ _ at hz
  have le : |(2:ℝ)^q * z| < 8 := by
    have p := (abs_sub (val T) y).trans (add_le_add (abs_val T) mass)
    have r := (abs_sub (val T - y) (val T - y - (2:ℝ)^q * z)).trans (add_le_add p hz)
    rw [sub_sub_cancel] at r
    linarith only [r,(small hq).2]
  have zero : z = 0 := by
    by_contra ne
    have iz : (1:ℤ) ≤ |z| := by have := abs_pos.mpr ne; omega
    have rz : (1:ℝ) ≤ |(z:ℝ)| := by exact_mod_cast iz
    rw [abs_mul,abs_of_pos (by positivity : 0 < (2:ℝ)^q)] at le
    have pow := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hq
    have m := mul_le_mul pow rz (by norm_num) (by positivity)
    norm_num at m
    linarith
  simpa only [zero,Int.cast_zero,mul_zero,sub_zero,y] using hz

theorem exposed (T : U → Prop) (u : U) :
    tensor T (.inr u) (.inr ((),false)) (.inr ((),true)) = val (T u) := by
  by_cases p : T u <;> simp [tensor,p,val,swapM,exchange]

theorem near_of_close {T X Y Z : U → Prop} (hq : 3 ≤ q)
    (cheap : variation a b c ≤ 3)
    (h : Close q (tensor T) (tensor X) (tensor Y) (tensor Z) a b c) :
    Near (error q) T X Y Z a b c := by
  intro u
  have one := h (.inr u) (.inr ((),false)) (.inr ((),true))
  simp only [exposed] at one
  exact remove_lattice hq _ _ _ _ cheap one

private theorem majority (norm : a+b+c=1) (small : 3*ε < 1)
    (low : variation a b c < 3-4*ε) (hb : b ≤ a) (hc : c ≤ a) :
    ε < a ∧ ε < a+b ∧ ε < a+c := by
  unfold variation at low
  have h₁ : ε < a := by linarith only [small,hb,hc,norm]
  have h₂ : ε < a+b := by
    linarith only [low,norm,hc,le_abs_self a,neg_le_abs b,le_abs_self c]
  have h₃ : ε < a+c := by
    linarith only [low,norm,hb,le_abs_self a,le_abs_self b,neg_le_abs c]
  exact ⟨h₁,h₂,h₃⟩

theorem dominant {T X Y Z : U → Prop} (norm : a+b+c=1) (sm : 3*ε < 1)
    (lo : variation a b c < 3-4*ε) (h : Near ε T X Y Z a b c)
    (hb : b ≤ a) (hc : c ≤ a) : T = X := by
  obtain ⟨h₁,h₂,h₃⟩ := majority norm sm lo hb hc
  funext u
  apply propext
  have lim := abs_le.mp (h u)
  constructor
  · intro t
    by_contra x
    by_cases y : Y u <;> by_cases z : Z u <;>
      simp [val,t,x,y,z] at lim <;> linarith
  · intro x
    by_contra t
    by_cases y : Y u <;> by_cases z : Z u <;>
      simp [val,t,x,y,z] at lim <;> linarith

theorem recover {T X Y Z : U → Prop} (norm : a+b+c=1) (sm : 3*ε < 1)
    (lo : variation a b c < 3-4*ε) (h : Near ε T X Y Z a b c) :
    T = X ∨ T = Y ∨ T = Z := by
  rcases le_total b a with hb|ha
  · rcases le_total c a with hc|hi
    · exact Or.inl (dominant norm sm lo h hb hc)
    · right; right
      have eq : variation c a b = variation a b c := by unfold variation;ring
      have near : Near ε T Z X Y c a b := by
        intro u
        rw [show c*val (Z u)+a*val (X u)+b*val (Y u) =
          a*val (X u)+b*val (Y u)+c*val (Z u) by ring]
        exact h u
      exact dominant (by linarith : c+a+b=1) sm (eq.trans_lt lo) near hi (hb.trans hi)
  · rcases le_total c b with hc|hi
    · right; left
      have eq : variation b a c = variation a b c := by unfold variation;ring
      have near : Near ε T Y X Z b a c := by
        intro u
        rw [add_comm (b*val (Y u)) (a*val (X u))]
        exact h u
      exact dominant (by linarith : b+a+c=1) sm (eq.trans_lt lo) near ha hc
    · right; right
      have eq : variation c a b = variation a b c := by unfold variation;ring
      have near : Near ε T Z X Y c a b := by
        intro u
        rw [show c*val (Z u)+a*val (X u)+b*val (Y u) =
          a*val (X u)+b*val (Y u)+c*val (Z u) by ring]
        exact h u
      exact dominant (by linarith : c+a+b=1) sm (eq.trans_lt lo) near (ha.trans hi) hi

theorem strict {T X Y Z : U → Prop} (hq : 3 ≤ q) (norm : a+b+c=1)
    (lo : variation a b c < 3-4*error q)
    (h : Close q (tensor T) (tensor X) (tensor Y) (tensor Z) a b c) :
    T = X ∨ T = Y ∨ T = Z :=
  recover norm (by linarith [(small hq).2] : 3*error q < 1) lo
    (near_of_close hq (by linarith [(small hq).1]) h)

end
end VerifierLift.Triple
