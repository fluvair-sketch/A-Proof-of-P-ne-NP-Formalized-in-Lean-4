import OwnSharp

/-! One problem, all sufficiently long lengths, no logarithmic
loss. The average is over every binary string at that length.
All times are steps of the original short machine itself. -/
namespace CoastlineQ.Own.Plain
open Complexity Complexity.TM
open KnotRoundTrip.Next
open Coast.Native (Bits words words_iff)
open Cylinder
open scoped Classical
noncomputable section

variable {j : ℕ} (A : TM j)
def sizeSet (d n : ℕ) (S : Finset Bits) :=
  S⊆words n ∧ S.Nonempty ∧ S.card*2^d=2^n

private theorem distribute (d : ℕ) (S : ℕ → Finset Bits) (y : ℕ → Bits)
    (sizes : ∀ n, d≤n → S n⊆words n ∧ (S n).card=2^(n-d) ∧
      (S n).card*2^d=(words n).card)
    (fill : ∀ H, ∃ N, ∀ n≥N, d≤n ∧ ∀ z∈S n, ∃ pad≥H, y pad=z)
    (fast : ∃ K N H, 0<K ∧ ∀ pad≥H, N≤(y pad).length → strict A K (y pad).length (y pad)) :
    ∃ K N, 0<K ∧ ∀ n≥N, sizeSet d n (S n) ∧ ∀ z∈S n, strict A K n z := by
  obtain ⟨K,B,H,pos,paid⟩ := fast
  obtain ⟨U,g⟩ := fill H
  refine ⟨K,max U B,pos,fun n l => ?_⟩
  obtain ⟨u,b⟩ := max_le_iff.mp l
  obtain ⟨small,h⟩ := g n u
  obtain ⟨sub,c,p⟩ := sizes n small
  refine ⟨⟨sub,Finset.card_pos.mp ((Nat.two_pow_pos _).trans_eq c.symm),p.trans (card n)⟩,?_⟩
  intro z m
  have len := (words_iff n _).mp (sub m)
  obtain ⟨a,v,rfl⟩ := h z m
  have ok := paid a v (b.trans_eq len.symm)
  rwa [len] at ok

theorem cylinder (active : A.qstart≠A.qhalt) :
    ∃ K N, 0<K ∧ ∀ n≥N, sizeSet (overhead A) n (block A n) ∧
      ∀ z∈block A n, strict A K n z :=
  distribute A _ _ _ (fraction A) (each A) (pages A active)

private theorem pointwise_from (d : ℕ) (S : ℕ → Finset Bits)
    (paid : ∃ K N, 0<K ∧ ∀ n≥N, sizeSet d n (S n) ∧ ∀ z∈S n, strict A K n z) :
    ∃ K N, 0<K ∧ ∀ n≥N, ∀ z∈S n, ∀ t f,
      A.reachesIn t (A.initCfg z) f → A.halted f → correct A z f → n^3<K*t^2 := by
  obtain ⟨K,N,pos,h⟩ := paid
  refine ⟨4*K^2,max N 1,by positivity,fun n l z m t f r b a => ?_⟩
  obtain ⟨low,one⟩ := max_le_iff.mp l
  have u := (h n low).2 z m t f r b a
  apply (square_floor one).trans_lt
  rw [Nat.mul_assoc,←mul_pow]
  exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left u (by decide)) (by decide)

theorem pointwise (active : A.qstart≠A.qhalt) :
    ∃ K N, 0<K ∧ ∀ n≥N, ∀ z∈block A n, ∀ t f,
      A.reachesIn t (A.initCfg z) f → A.halted f → correct A z f → n^3<K*t^2 :=
  pointwise_from A (overhead A) (block A) (cylinder A active)

def completes (U : Bits → ℕ) :=
  ∀ z, ∃ t f, t≤U z ∧ A.reachesIn t (A.initCfg z) f ∧ A.halted f ∧ correct A z f

theorem completes_of_bound {U : ℕ → ℕ} (h : A.DecidesInTime Shore.Q U) :
    completes A (fun z => U z.length) := by
  intro z
  obtain ⟨c,t,m,r,b,yes,no⟩ := h z
  refine ⟨t,c,m,r,b,yes,fun e => ?_⟩
  by_contra absent
  exact (by decide : Γ.one≠Γ.zero) (e.symm.trans (no absent))

theorem obligated {K n : ℕ} {z : Bits} (g : strict A K n z)
    {U : Bits → ℕ} (h : completes A U) : Size.width n<K*U z := by
  obtain ⟨t,f,l,r,b,a⟩ := h z
  exact (g t f r b a).trans_le (Nat.mul_le_mul_left _ l)

private theorem sum_bound {U : Bits → ℕ} {K d n : ℕ} {S : Finset Bits}
    (pop : sizeSet d n S) (bill : ∀ z∈S, Size.width n<K*U z) :
    2^n*Size.width n<(2^d*K)*(∑ z∈words n, U z) := by
  obtain ⟨sub,nz,count⟩ := pop
  have cheap : (∑ _z∈S, Size.width n)<(∑ z∈S, K*U z) :=
    Finset.sum_lt_sum_of_nonempty nz bill
  rw [Finset.sum_const,smul_eq_mul,←Finset.mul_sum] at cheap
  have more : (∑ z∈S, U z)≤∑ z∈words n, U z :=
    Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)
  rw [←count,Nat.mul_comm S.card,Nat.mul_assoc,Nat.mul_assoc]
  exact Nat.mul_lt_mul_of_pos_left (cheap.trans_le (Nat.mul_le_mul_left _ more)) (Nat.two_pow_pos _)

private theorem average_from (d : ℕ) (S : ℕ → Finset Bits)
    (paid : ∃ K N, 0<K ∧ ∀ n≥N, sizeSet d n (S n) ∧ ∀ z∈S n, strict A K n z) :
    ∃ K N, 0<K ∧ ∀ n≥N, ∀ U : Bits → ℕ, completes A U →
      2^n*Size.width n<K*(∑ z∈words n, U z) := by
  obtain ⟨K,N,p,h⟩ := paid
  refine ⟨2^(d)*K,N,Nat.mul_pos (Nat.two_pow_pos _) p,fun n l U ok => ?_⟩
  obtain ⟨pop,bill⟩ := h n l
  exact sum_bound pop (fun z m => obligated A (bill z m) ok)

theorem average (active : A.qstart≠A.qhalt) :
    ∃ K N, 0<K ∧ ∀ n≥N, ∀ U : Bits → ℕ, completes A U →
      2^n*Size.width n<K*(∑ z∈words n, U z) :=
  average_from A (overhead A) (block A) (cylinder A active)

private theorem bound_from {U : ℕ → ℕ} (h : A.DecidesInTime Shore.Q U)
    (d : ℕ) (S : ℕ → Finset Bits)
    (paid : ∃ K N, 0<K ∧ ∀ n≥N, sizeSet d n (S n) ∧ ∀ z∈S n, strict A K n z) :
    ∃ K N, 0<K ∧ ∀ n≥N, Size.width n<K*U n := by
  obtain ⟨K,N,pos,p⟩ := paid
  refine ⟨K,N,pos,fun n l => ?_⟩
  obtain ⟨⟨sub,nz,_⟩,g⟩ := p n l
  obtain ⟨z,m⟩ := nz
  have len := (words_iff n z).mp (sub m)
  have b : Size.width n<K*U z.length := obligated A (g z m) (completes_of_bound A h)
  rwa [len] at b

theorem bound {U : ℕ → ℕ} (h : A.DecidesInTime Shore.Q U) :
    ∃ K N, 0<K ∧ ∀ n≥N, Size.width n<K*U n :=
  bound_from A h (overhead A) (block A) (cylinder A (alive A h))

theorem average_decider {U : ℕ → ℕ} (h : A.DecidesInTime Shore.Q U) :
    ∃ K N, 0<K ∧ ∀ n≥N, ∀ T : Bits → ℕ, completes A T →
      2^n*Size.width n<K*(∑ z∈words n, T z) :=
  average A (alive A h)

end
end CoastlineQ.Own.Plain
#print axioms CoastlineQ.Own.Plain.cylinder
#print axioms CoastlineQ.Own.Plain.pointwise
#print axioms CoastlineQ.Own.Plain.average
#print axioms CoastlineQ.Own.Plain.bound
#print axioms CoastlineQ.Own.Plain.average_decider
