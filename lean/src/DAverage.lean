import DTrade
import DSource

/-! Use every crossing of every cut, with the actual run time of each
diagonal input and no fixed transcript cutoff. The result is an integer
inequality; taking logs yields the average-time lower bound. -/
namespace KnotRoundTrip.Next.Inside
open Complexity BarrierRoundTrip
open PNP.ClockBridge
open Register (Gate)
open Thread (Built)
open Plain (sound)
open Tape (accepts realizes)
open Finset
open scoped Classical
noncomputable section

variable {M : OneHead} {g : W → W} {D : Gate} {k : ℕ}

def populationSize (k : ℕ) := 2^(k^3)
def errors (g : W → W) (D : Gate) (k : ℕ) :=
  ∑ u : Data k, ∑ v : Data k, taken g D u v
def determinantSum (g : W → W) (D : Gate) (k : ℕ) :=
  ∑ u : Data k, ∑ v : Data k, if u=v then 0 else
    (JointLink.linked JointLink.Y (source u v) (g (source u v)) (D (source u v))).natAbs

theorem weighted (g : W → W) (D : Gate) (k : ℕ) :
    16*errors g D k ≤ determinantSum g D k := by
  unfold errors determinantSum
  rw [mul_sum]
  refine sum_le_sum (fun u _ => ?_)
  rw [mul_sum]
  refine sum_le_sum (fun v _ => ?_)
  by_cases p : trace g D u v
  · have a := p.2.2.2.2.2.2.1
    have v' : u≠v := p.1
    simp only [taken,ite_eq_left p,ite_eq_right v',mul_one]
    omega
  rw [taken,ite_eq_right p,mul_zero];exact Nat.zero_le _

def sequence (M : OneHead) (time : Data k → ℕ) (j : Fin (cuts k)) (u : Data k) :=
    path M u (time u) j
def running (M : OneHead) (time : Data k → ℕ) :=
    ∀ u, accepts M (M.start (query u u)) (time u)

theorem merged (b : ∀ x, Built x (g x)) (s : ∀ x, sound x (g x) (D x))
    (impl : realizes M D) {time : Data k → ℕ} (good : running M time) (i : Fin (cuts k)) :
    Coding.pairs (sequence M time i) ≤ populationSize k + errors g D k := by
  let f := sequence M time i
  have q (u v : Data k) :
      (if f v=f u then (1:ℕ) else 0) ≤ (if v=u then 1 else 0)+taken g D u v := by
    by_cases e : v=u
    · simp [e]
    by_cases y : f v=f u
    · obtain ⟨m,a⟩ := Tape.splice (paste M u v i) (good u) (good v) y.symm
      obtain ⟨_,x⟩ := impl (source u v) (Guard.start (source u v))
      have t := hit b s (Ne.symm e) (Tape.consistent x a)
      simp [taken,y,t]
    simp [y]
  have p := sum_le_sum (s:=univ) fun u _ => sum_le_sum (s:=univ) fun v _ => q u v
  simp only [Coding.pairs,Coding.freq,card_filter]
  apply p.trans_eq
  have single (u : Data k) : (∑ v : Data k, if v=u then (1:ℕ) else 0)=1 := by simp
  simp only [sum_add_distrib,single,sum_const,card_univ,population,nsmul_eq_mul,
    Nat.cast_id,mul_one,populationSize,errors]

theorem charge_total {time : Data k → ℕ} (M : OneHead) :
    (∑ i, Coding.charge (sequence M time i))≤ (∑ u, time u)+populationSize k*cuts k := by
  simp only [Coding.charge,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_id,population]
  rw [sum_comm,mul_comm]
  exact Nat.add_le_add_right (sum_le_sum (fun u _ =>
    Tape.pay M (M.start (query u u)) (seam k) (range k) (time u))) _

theorem average (b : ∀ x, Built x (g x)) (s : ∀ x, sound x (g x) (D x))
    (impl : realizes M D) {time : Data k → ℕ} (good : running M time) :
    let n := populationSize k
    let c := cuts k
    let T := ∑ u, time u
    (n^2)^(n*c) ≤ (n+errors g D k)^(n*c)*(M.states+1)^(T+n*c) ∧
    16*errors g D k ≤ determinantSum g D k := by
  let n := populationSize k
  have each (i : Fin (cuts k)) :
      (n^2)^n ≤ (n+errors g D k)^n*(M.states+1)^Coding.charge (sequence M time i) := by
    have h := Coding.rate (sequence M time i) (population k)
    rw [population] at h
    exact h.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (merged b s impl good i) n))
  have p := Finset.prod_le_prod (s:=univ) (fun i _ => each i)
  rw [prod_const,card_univ,Fintype.card_fin,prod_mul_distrib,prod_const,
    card_univ,Fintype.card_fin,prod_pow_eq_pow_sum,←pow_mul (n^2) n,←pow_mul (n+errors g D k) n] at p
  exact ⟨p.trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (Nat.succ_pos _) (charge_total M))),weighted _ _ _⟩

theorem diagonal (b : ∀ x, Built x (g x)) (s : ∀ x, sound x (g x) (D x))
    (impl : realizes M D) (k : ℕ) : ∃ time : Data k → ℕ, running M time := by
  have stop (u : Data k) : ∃ t, accepts M (M.start (query u u)) t := by
    obtain ⟨r,l⟩ := impl (source u u) (Guard.start (source u u))
    rw [Tape.done,refuse b s] at l
    exact ⟨_,l⟩
  exact Classical.axiomOfChoice stop

end
end KnotRoundTrip.Next.Inside
