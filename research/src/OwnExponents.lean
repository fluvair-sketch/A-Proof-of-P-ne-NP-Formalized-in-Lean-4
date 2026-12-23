import OwnDensity

/-! Rational exponents without rounding functions or asymptotic
casts. The language is exactly the archived Q, independent of a,b.
No implication excluding all polynomials is claimed. -/
namespace CoastlineQ.Own.Cylinder
open Complexity Complexity.TM
open KnotRoundTrip.Next
open PNPBlueprint.ClockDescent.BinaryClock
open scoped Classical
noncomputable section

variable {a b n K t : ℕ}

theorem square_floor (l : 0<n) : n^3≤4*(Size.width n)^2 := by
  have pos : 1≤Nat.sqrt n := Nat.le_sqrt.mpr l
  have scale : n≤4*(Nat.sqrt n)^2 := by
    have g := Nat.lt_succ_sqrt n
    nlinarith
  calc
    _ = n^2*n := by ring
    _ ≤ n^2*(4*(Nat.sqrt n)^2) := Nat.mul_le_mul_left _ scale
    _ = _ := by unfold Size.width;ring

theorem compare_powers (h : 2*a<3*b) (c : ℕ) (l : 0<n)
    (scale : Size.width n<K*t*(n.size+1))
    (budget : (4^b*K^(2*b)*c^2)*(n.size+1)^(2*b)≤n) :
    c*n^a<t^b := by
  have positive : b>0 := by omega
  have left := Nat.pow_le_pow_left (square_floor l) b
  have right := Nat.pow_lt_pow_left scale (show 2*b≠0 by omega)
  rw [mul_pow,←pow_mul,←pow_mul] at left
  have strict := left.trans_lt (Nat.mul_lt_mul_of_pos_left right (by positivity))
  by_contra! low
  apply Nat.not_le_of_lt strict
  calc
    _ = 4^b*K^(2*b)*(n.size+1)^(2*b)*(t^b)^2 := by
      rw [mul_pow,mul_pow,←pow_mul t,Nat.mul_comm b 2]
      ring
    _ ≤ 4^b*K^(2*b)*(n.size+1)^(2*b)*(c*n^a)^2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left low 2)
    _ = (4^b*K^(2*b)*c^2)*(n.size+1)^(2*b)*n^(2*a) := by
      rw [mul_pow c,←pow_mul n a 2,Nat.mul_comm a 2];ring
    _ ≤ n*n^(2*a) := Nat.mul_le_mul_right _ budget
    _ = n^(2*a+1) := (pow_succ' _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right l h

theorem scale_cut (K c : ℕ) (h : 2*a<3*b) :
    ∃ N, ∀ n≥N, ∀ t, Size.width n<K*t*(n.size+1) → c*n^a<t^b := by
  obtain ⟨m,g⟩ := log_poly_eventually_linear (2*(4^b*K^(2*b)*c^2)) (2*b)
  refine ⟨max m 1,fun n big t fee => ?_⟩
  obtain ⟨r,u⟩ := max_le_iff.mp big
  have q := g n r
  rw [Nat.mul_assoc 2] at q
  exact compare_powers h _ u fee (by omega)

theorem powers {j : ℕ} (A : TM j) {U : ℕ → ℕ} (ok : A.DecidesInTime Shore.Q U)
    (h : 2*a<3*b) (c : ℕ) :
    ∃ N, ∀ n≥N, c*n^a<(U n)^b := by
  obtain ⟨K,L,_,g⟩ := bound A ok
  obtain ⟨M,u⟩ := scale_cut K c h
  exact ⟨max L M,fun n l => u n (max_le_iff.mp l).2 _ (g n (max_le_iff.mp l).1)⟩

private theorem upgrade {j : ℕ} (A : TM j) (d : ℕ) (S : ℕ → Finset (List Bool))
    (sz : ∀ n, d≤n → S n⊆Coast.Native.words n ∧ (S n).card=2^(n-d) ∧
      (S n).card*2^d=(Coast.Native.words n).card)
    (paid : ∃ K N, 0<K ∧ ∀ n≥N, d≤n ∧ ∀ z∈S n, hard A K n z)
    (h : 2*a<3*b) (c : ℕ) :
    ∃ N, ∀ n≥N,
      (S n).card*2^d=2^n ∧
      ∀ z∈S n, ∀ t f, A.reachesIn t (A.initCfg z) f → A.halted f →
        correct A z f → c*n^a<t^b := by
  obtain ⟨K,L,_,g⟩ := paid
  obtain ⟨M,u⟩ := scale_cut K c h
  refine ⟨max L M,fun n l => ?_⟩
  obtain ⟨x,y⟩ := max_le_iff.mp l
  obtain ⟨p,cost⟩ := g _ x
  exact ⟨(sz n p).2.2.trans (card _),fun z m t f r halt ok =>
    u _ y _ (cost z m t f r halt ok)⟩

theorem positive_fraction {j : ℕ} (A : TM j) (active : A.qstart≠A.qhalt)
    (h : 2*a<3*b) (c : ℕ) :
    ∃ N, ∀ n≥N,
      (block A n).card*2^(overhead A)=2^n ∧
      ∀ z∈block A n, ∀ t f, A.reachesIn t (A.initCfg z) f → A.halted f →
        correct A z f → c*n^a<t^b :=
  upgrade A (overhead A) (block A) (fraction A) (all_words A active) h c

theorem no_linear {j : ℕ} (A : TM j) {U : ℕ → ℕ} (ok : A.DecidesInTime Shore.Q U) :
    ¬BigO U (fun n => n) := by
  intro fast
  obtain ⟨c,v⟩ := BigO.exists_nat_bound fast
  obtain ⟨m,e⟩ := v
  obtain ⟨N,l⟩ := powers A ok (a:=1) (b:=1) (by decide) c
  have q := l (max N m) (le_max_left ..)
  rw [pow_one,pow_one] at q
  exact Nat.not_le_of_lt q (e _ (le_max_right ..))

end
end CoastlineQ.Own.Cylinder
#print axioms CoastlineQ.Own.Cylinder.powers
#print axioms CoastlineQ.Own.Cylinder.positive_fraction
#print axioms CoastlineQ.Own.Cylinder.no_linear
