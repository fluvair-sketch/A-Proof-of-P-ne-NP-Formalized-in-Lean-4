import DDirect

/-! An unconditional average time lower bound on a fixed language,
with no deadline assumption. The input was not paired with any address.
OneHead has permanent input labels, one writable symbol per site, and
one physical head. No analogous bound for multiple heads is asserted. -/
namespace KnotRoundTrip.Next.Inside.Direct
open Complexity Complexity.SAT
open PNP.ClockBridge
open Finset
open scoped Classical
noncomputable section
variable {k : ℕ} {M : OneHead} {time : Data k → ℕ}

theorem one_cut (h : solves M) (p : runs M time) (j : Fin (B k)) :
    (populationSize k)^(populationSize k) ≤ (M.states+1)^Coding.charge (record M time j) := by
  let f := record M time j
  let n := populationSize k
  have a : Coding.pairs f=n := by
    have e (u : Data k) : Coding.freq f (f u)=1 := by
      have eq : (univ.filter (fun v => f v=f u))={u} := by
        ext v;rw [mem_filter,mem_singleton,and_iff_right (mem_univ _)]
        exact (separates h p j).eq_iff
      rw [Coding.freq,eq,card_singleton]
    rw [Coding.pairs]
    simp only [e,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id,mul_one,population];rfl
  have c := Coding.rate f (population k)
  rw [population] at c
  change (n^2)^n≤Coding.pairs f^n*(M.states+1)^Coding.charge f at c
  rw [a,pow_right_comm n 2 n,pow_two] at c
  exact Nat.le_of_mul_le_mul_left c (Nat.pow_pos (Nat.two_pow_pos _))

theorem lower (h : solves M) (p : runs M time) :
    let n := populationSize k
    let c := B k
    let t := ∑ u, time u
    n^(n*c) ≤ (M.states+1)^(t+n*c) := by
  have q : (∑ i, Coding.charge (record M time i)) ≤
      (∑ u, time u)+populationSize k*B k := by
    simp only [Coding.charge,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul,Nat.cast_id,population]
    rw [sum_comm,mul_comm]
    exact Nat.add_le_add_right (sum_le_sum (fun u _ =>
      Tape.pay M (M.start (word u u)) (atCut k) (once k) (time u))) _
  have u := Finset.prod_le_prod (s:=univ) (fun i _ => one_cut h p i)
  rw [prod_const,card_univ,Fintype.card_fin,prod_pow_eq_pow_sum,←pow_mul] at u
  exact u.trans (Nat.pow_le_pow_right (Nat.succ_pos _) q)

theorem exponent (h : solves M) (p : runs M time) {b : ℕ} (alphabet : M.states+1≤2^b) :
    k^3*(populationSize k*B k) ≤ b*((∑ u, time u)+populationSize k*B k) := by
  have q := (lower h p).trans (Nat.pow_le_pow_left alphabet _)
  change (2^(k^3))^(populationSize k*B k) ≤ (2^b)^((∑u,time u)+populationSize k*B k) at q
  rw [←pow_mul,←pow_mul (2:ℕ) b] at q
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp q

theorem asymptotic (h : solves M) (p : runs M time) {b : ℕ}
    (alphabet : M.states+1≤2^b) (long : 2*b ≤ k^3) :
    populationSize k*(16*k^7) ≤ b*∑ u, time u := by
  have a := exponent h p alphabet
  have q := Nat.mul_le_mul_right (populationSize k*B k) long
  have e : k^3*(populationSize k*B k)=2*(populationSize k*(16*k^7)) := by
    unfold B;ring
  rw [e] at a q
  rw [Nat.mul_add] at a
  rw [Nat.mul_assoc] at q
  omega

/-- On an actual input of this length: the result, the exact
pair of input-length inequalities, and the single-head running time. -/
theorem actual (h : solves M) (pos : 0<k) {b : ℕ}
    (alphabet : M.states+1≤2^b) (long : 2*b ≤ k^3) :
    ∃ (u : Data k) (r : ℕ),
      word u u∉ThreeSAT.language ∧ B k≤(word u u).length ∧
      (word u u).length ≤ 1714*k^4 ∧
      Tape.accepts M (M.start (word u u)) r ∧ 16*k^7≤b*r := by
  obtain ⟨t,p⟩ := schedule h k
  have a := asymptotic h p alphabet long
  by_contra! no
  have f (u : Data k) : b*t u < 16*k^7 := by
    have z := bounds k pos
    exact no u (t u) (mt (ordinary _ _).mp (fun ne => ne rfl))
      (by rw [length];exact z.1) (by rw [length];exact z.2.1) (p u)
  have v : (∑ u, b*t u) < ∑ _u : Data k, 16*k^7 :=
    sum_lt_sum_of_nonempty univ_nonempty (fun u _ => f u)
  rw [←mul_sum,sum_const,nsmul_eq_mul,Nat.cast_id,card_univ,population] at v
  exact not_lt_of_ge a v

end
end KnotRoundTrip.Next.Inside.Direct
