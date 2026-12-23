import ScreenAntipodal

/-! Sharp worst-case error for the embedded box. Contrast with the
same finite Boolean vertices: one continuous real statistic is already
injective on all of them. There is no real-number machine assumption. -/
namespace KnotRoundTrip.Next.Spot.Ordered.Screen
open Complexity Complexity.SAT BarrierRoundTrip
open Elevator.Middle (W)
open Chambers (width zero)
open Chambers.Geo (Space cube draw)
open unitInterval
open scoped Classical
noncomputable section

variable {w : W} {i j : ℕ}

def close (p q : Space) (r : ℝ) := ∀ k, |p k-q k|≤r

theorem loss {p q y : Space} {r : ℝ} (a : separated i j p q)
    (b : close p y r) (c : close q y r) : (1:ℝ)/2≤r := by
  obtain ⟨k,_,m⟩ := a
  have f := abs_le.mp (b k)
  have g := abs_le.mp (c k)
  rcases m with m|m <;> linarith [m.1,m.2]

theorem lower (a : axis w i) (b : axis w j) (e : i≠j)
    {F : Space → ℂ} (c : ContinuousOn F (after true (Z w) 0)) (D : ℂ → Space)
    {r : ℝ} (t : ∀ p∈after true (Z w) 0, close p (D (F p)) r) : (1:ℝ)/2≤r := by
  obtain ⟨p,u,q,v,h,_,m⟩ := unavoidable a b e c
  have l := t p u
  rw [m] at l;exact loss h l (t q v)

theorem best (a : axis w i) (b : axis w j) (e : i≠j) (r : ℝ) :
    (∃ (F : Space → ℂ) (D : ℂ → Space), ContinuousOn F (after true (Z w) 0) ∧
      ∀ p∈after true (Z w) 0, close p (D (F p)) r) ↔ (1:ℝ)/2≤r := by
  constructor
  · rintro ⟨F,D,c,t⟩;exact lower a b e c D t
  intro h
  refine ⟨fun _ => 0,fun _ _ => 1/2,continuous_const.continuousOn,fun p u k => ?_⟩
  obtain ⟨l,v⟩ := u.1.1 k
  change |p k-1/2|≤r
  rw [abs_le];constructor <;> linarith

/-- On the embedded subcube a fixed point in that very subcube
attains the same error, so the decoder can stay in the fiber. -/
theorem center_in (a : axis w i) (b : axis w j) :
    ∃ p∈after true (Z w) 0, ∀ q, box3 q → close (embed i j q) p (1/2) := by
  have h : in01 (1/2) := by constructor <;> norm_num
  refine ⟨_,embed_ok a b (q:=(1/2,1/2,1/2)) ⟨h,h,h⟩,?_⟩
  intro q u k
  have small {x : ℝ} (v : in01 x) : |x-1/2|≤1/2 := by
    obtain ⟨l,r⟩ := v;rw [abs_le];constructor <;> linarith
  by_cases f : k=j
  · subst k;simp only [embed,adjust,Function.update_self];exact small u.2.2
  simp only [embed,adjust,Function.update_of_ne f,sheet]
  split
  · norm_num
  split
  · exact small u.1
  split
  · exact small u.2.1
  norm_num

def binary : ℕ → Space → ℝ
  | 0,_ => 0
  | n+1,p => p n+binary n p/2

theorem binary_c (n : ℕ) : Continuous (binary n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih => exact (continuous_apply _).add (ih.div_const _)

theorem range_binary {p : Space} (h : Chambers.Geo.unit p) (n : ℕ) :
    0≤binary n p ∧ binary n p<2 := by
  induction n with
  | zero => norm_num [binary]
  | succ n ih =>
    obtain ⟨a,b⟩ := h n
    rw [binary];constructor <;> linarith [ih.1,ih.2]

def boolean (p : Space) := ∀ k, endValue (p k)
theorem reads_binary {p q : Space} (a : Chambers.Geo.unit p) (b : Chambers.Geo.unit q)
    (x : boolean p) (y : boolean q) (n : ℕ) (e : binary n p=binary n q) :
    ∀ k, k<n → p k=q k := by
  induction n with
  | zero => intros;omega
  | succ n ih =>
    rw [binary,binary] at e
    obtain ⟨l,r⟩ := range_binary a n
    obtain ⟨m,u⟩ := range_binary b n
    have h : p n=q n := by
      rcases x n with h|h <;> rcases y n with t|t <;> linarith
    intro k d
    by_cases f : k=n
    · rw [f];exact h
    exact ih (by linarith) k (by omega)

theorem discrete (φ : CNF) :
    Continuous (binary (width φ)) ∧
    Set.InjOn (binary (width φ)) {p | p∈cube φ ∧ boolean p} := by
  refine ⟨binary_c _,?_⟩
  rintro p ⟨u,x⟩ q ⟨v,y⟩ e
  funext k
  rcases lt_or_ge k (width φ) with h|h
  · exact reads_binary u.1 v.1 x y _ e _ h
  rw [Chambers.Geo.finite_support u _ h,Chambers.Geo.finite_support v _ h]

theorem actual_vertices {φ : CNF} {a b : TotalAssignment}
    (p : Chambers.vertex φ a) (q : Chambers.vertex φ b) :
    binary (width φ) (draw a)=binary (width φ) (draw b) ↔ a=b := by
  have f (z) : boolean (draw z) := by
    intro k;cases h : z k <;> simp [endValue,draw,h]
  refine ⟨fun h => ?_,fun h => by rw [h]⟩
  have d := (discrete φ).2 ⟨Chambers.Geo.include_vertex p,f _⟩
    ⟨Chambers.Geo.include_vertex q,f _⟩ h
  funext k
  have u := congrFun d k
  cases r : a k <;> cases s : b k <;> simp_all only [draw,ite_true,
    Bool.false_eq_true,ite_false,one_ne_zero,zero_ne_one]

end
end KnotRoundTrip.Next.Spot.Ordered.Screen
