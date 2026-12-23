import CarryCopy

/-! Assigning a group element to a public transformation is an
extra hypothesis. It is incompatible with detecting a nontrivial
closed operation if the indicated memory diagrams commute.
The theorem places no such requirement on ordinary programs. -/
namespace KnotRoundTrip.Next.Coherence
open Complexity Complexity.SAT BarrierRoundTrip
open Elevator.Middle (W)
open Spot (wire forget k15)
open Spot.Ordered (code)
open scoped Classical
noncomputable section

def eqRun (d a : Bool) (f g h : Op) :=
  ∀ z w, legal d a z w → run g z (run f z w)=run h z w

variable {d : Bool} {f g : Op}

abbrev Label (G : Type*) := Bool → Bool → Op → G
def coherent {G : Type*} [Group G] (d : Bool) (L : Label G) :=
  ∀ {a b c : Bool} {f g h : Op}, allowed d a b f → allowed d b c g →
    allowed d a c h → eqRun d a f g h → L a c h=L b c g*L a b f

theorem left_eq (d : Bool) (f g : Op) : eqRun d false (fork f g) keepLeft f :=
  select_left d f g
theorem right_eq (d : Bool) (f g : Op) : eqRun d false (fork f g) keepRight g :=
  select_right d f g
theorem unit_eq (d : Bool) : eqRun d false stay stay stay := by
  intro z w _
  simp [run,stay]

theorem vanish {G : Type*} [Group G] {L : Label G} (u : coherent d L) (p : endo d f) :
    L false false f=1 := by
  have i := stay_ok d
  have a := paired i i
  have left := choose_left d
  have right := choose_right d
  have l := u a left i (left_eq d stay stay)
  have r := u a right i (right_eq d stay stay)
  have z : L true false keepLeft=L true false keepRight :=
    mul_right_cancel (l.symm.trans r)
  have e := u i i i (unit_eq d)
  have b : L false false stay=1 :=
    mul_right_cancel (e.symm.trans (one_mul _).symm)
  have k := paired i p
  rw [u k right p (right_eq d stay f),←z,←u k left i (left_eq d stay f),b]

def error (d : Bool) (L : Label ℤ) (δ : ℤ) :=
  ∀ {a b c : Bool} {f g h : Op}, allowed d a b f → allowed d b c g →
    allowed d a c h → eqRun d a f g h → |L a c h-(L b c g+L a b f)|≤δ

theorem spread {L : Label ℤ} {δ : ℤ} (u : error d L δ)
    (p : endo d f) (q : endo d g) :
    |L false false f-L false false g|≤2*δ := by
  have a := paired p q
  have b := paired q p
  have h := choose_left d
  have t := choose_right d
  have k := abs_le.mp (u a h p (left_eq _ _ _))
  have j := abs_le.mp (u a t q (right_eq _ _ _))
  have x := abs_le.mp (u b h q (left_eq _ _ _))
  have y := abs_le.mp (u b t p (right_eq _ _ _))
  rw [abs_le];constructor <;> omega

theorem bound {L : Label ℤ} {δ : ℤ} (u : error d L δ)
    (p : endo d f) : |L false false f|≤3*δ := by
  have i := stay_ok d
  have k := abs_le.mp (spread u p i)
  have j := abs_le.mp (u i i i (unit_eq d))
  rw [abs_le];constructor <;> omega

def repeatOp (f : Op) : ℕ → Op
  | 0 => stay
  | n+1 => stack (repeatOp f n) f

theorem repeated (p : endo d f) (n : ℕ) : endo d (repeatOp f n) := by
  induction n with
  | zero => exact stay_ok d
  | succ n ih => exact composed ih p

theorem homogeneous {L : Label ℤ} {δ : ℤ} (u : error d L δ)
    (p : endo d f) (law : ∀ n : ℕ, L false false (repeatOp f n)=n*L false false f) :
    L false false f=0 := by
  let n := (3*δ).toNat+1
  have v := bound u (repeated p n)
  rw [law n,abs_mul,Int.abs_natCast] at v
  by_contra h
  have a : (1:ℤ)≤|L false false f| := Int.add_one_le_of_lt (abs_pos.mpr h)
  have c := mul_le_mul_of_nonneg_left a (Int.natCast_nonneg n)
  rw [mul_one] at c
  unfold n at v c;omega

/-- No homogeneity assumption. Squaring cannot increase the allowed
bound, but it increases every violation strictly. -/
theorem sharp {L : Label ℤ} {δ : ℤ} (u : error d L δ)
    (p : endo d f) : |L false false f|≤δ := by
  by_contra! n
  have grow (k : ℕ) : ∃ g, endo d g ∧ δ+(k:ℤ) < |L false false g| := by
    induction k with
    | zero => exact ⟨f,p,by simpa using n⟩
    | succ k ih =>
      obtain ⟨g,a,h⟩ := ih
      have r := composed a a
      have m := abs_le.mp (u a a r (fun z w _ => (exec g g z w).symm))
      refine ⟨_,r,?_⟩
      rcases le_total 0 (L false false g) with e|e
      · rw [abs_of_nonneg e] at h
        exact lt_of_lt_of_le (by omega) (le_abs_self _)
      rw [abs_of_nonpos e] at h
      exact lt_of_lt_of_le (by omega) (neg_le_abs _)
  obtain ⟨g,a,h⟩ := grow (2*δ).toNat
  have c := bound u a
  omega

theorem attained (d : Bool) {δ : ℤ} (p : 0≤δ) :
    ∃ L, error d L δ ∧ ∀ f, endo d f → |L false false f|=δ := by
  refine ⟨fun _ _ _ => δ,?_,fun _ _ => abs_of_nonneg p⟩
  intro _ _ _ _ _ _ _ _ _ _
  change |δ-(δ+δ)|≤δ
  rw [abs_le];constructor <;> omega

end
end KnotRoundTrip.Next.Coherence
