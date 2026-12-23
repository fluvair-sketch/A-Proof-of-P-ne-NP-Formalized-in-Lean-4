import QAcross
import IUnified

/-! Error amplification from a shortfall of d bits per cut on
average. All the counted events use the actual printed formula,
its real opposed parents and its predetermined positive address. -/
namespace KnotRoundTrip.Next.Floor
open Complexity BarrierRoundTrip PNP.ClockBridge
open Inside (Data populationSize population cuts)
open Inside.Comparisons (count)
open Thread (Built)
open Register (Gate)
open Plain (sound)
open Finset
open scoped Classical
noncomputable section
attribute [local irreducible] print
open Ports (Bits)
variable {k n : ℕ} {M : TM n} {T S : ℕ → ℕ} {g : Bits → Bits} {D : Gate}

def events (g : Bits → Bits) (D : Gate) (k : ℕ) :=
  count fun u v : Data k => Witnessed g D (Inside.source u v)

theorem rate (b : ∀ y, Built y (g y)) (s : ∀ y, sound y (g y) (D y))
    (h : M.DecidesInTimeSpace (allow D) T S) (k : ℕ) :
    let N := overall k
    let a := Multiple.exponent M (S N)
    let n := populationSize k
    let c := cuts k
    (n^2)^(n*c) ≤ (n+2*events g D k)^(n*c)*2^(a*(n*T N)) := by
  let N := overall k
  let w : Data k → Data k → Bits := tested (address k)
  let a := Multiple.exponent M (S N)
  obtain ⟨P,alph,p⟩ := Multiple.fixed_length h N
  have r (u : Data k) : ∃ j, j≤T N ∧ Tape.accepts P (P.start (w u u)) j := by
    obtain ⟨j,c,e⟩ := p _ (full u u)
    rw [decide_eq_true (diagonal b s u)] at e
    exact ⟨j,c,e⟩
  choose t cap accept using r
  let R (u v : Data k) := Witnessed g D (Inside.source u v)
  have issue (u v : Data k) (i : ℕ) (e : Tape.accepts P (P.start (w u v)) i) :
      u=v ∨ R u v := by
    by_cases eq : u=v
    · exact .inl eq
    obtain ⟨_,_,z⟩ := p _ (full u v)
    exact .inr ((witness_iff b s u v).mpr ⟨eq,of_decide_eq_true (Tape.consistent z e)⟩)
  have q := Inside.Comparisons.lower w (boundary k) (once k)
    (splice P (address k)) (time:=t) accept R issue
  have lim : (∑ u,t u) ≤ populationSize k*T N := by
    have eq := sum_le_sum (s:=univ) fun u _ => cap u
    simpa only [sum_const,nsmul_eq_mul,Nat.cast_id,card_univ,population,populationSize] using eq
  have up : P.states^(∑ u,t u) ≤ 2^(a*(populationSize k*T N)) := by
    rw [pow_mul]
    exact (Nat.pow_le_pow_left ((Nat.le_succ _).trans alph) _).trans
      (Nat.pow_le_pow_right (Nat.two_pow_pos _) lim)
  exact q.trans (Nat.mul_le_mul_left _ up)

theorem multiply {a t c E l d : ℕ} (cc : 0<c)
    (short : a*t+d*c≤l*c)
    (q : ((2^l:ℕ)^2)^(2^l*c) ≤ (2^l+2*E)^(2^l*c)*2^(a*(2^l*t))) :
    2^l*(2^d-1)≤2*E := by
  let n := 2^l
  have pos : 0<n := Nat.two_pow_pos _
  have lim : a*(n*t)+d*(n*c) ≤ l*(n*c) := by
    rw [mul_left_comm a n,mul_left_comm d n,←Nat.mul_add,mul_left_comm l n]
    exact Nat.mul_le_mul_left _ short
  have down : 2^(a*(n*t))*(2^d)^(n*c) ≤ n^(n*c) := by
    change (2:ℕ)^(a*(n*t))*(2^d)^(n*c)≤(2^l)^(n*c)
    rw [←pow_mul,←pow_add,←pow_mul]
    exact Nat.pow_le_pow_right (by decide) lim
  have chain : (n*(n*2^d))^(n*c) ≤ (n*(n+2*E))^(n*c) := by
    rw [←mul_assoc,←pow_two,mul_pow,mul_pow n]
    apply (Nat.mul_le_mul_right _ q).trans
    rw [mul_assoc,mul_comm (n^(n*c))]
    exact Nat.mul_le_mul_left _ down
  have z := (Nat.pow_le_pow_iff_left (Nat.mul_pos pos cc).ne').mp chain
  have a' := Nat.le_of_mul_le_mul_left z pos
  rw [Nat.mul_sub,Nat.mul_one]
  change n*2^d-n ≤ _
  omega

theorem many (b : ∀ y, Built y (g y)) (s : ∀ y, sound y (g y) (D y))
    (h : M.DecidesInTimeSpace (allow D) T S) (pos : 0<k) {d : ℕ}
    (short : Multiple.exponent M (S (overall k))*T (overall k)+d*cuts k≤64*k^7) :
    populationSize k*(2^d-1) ≤ 2*events g D k := by
  rw [show 64*k^7=k^3*cuts k by unfold cuts;ring] at short
  exact multiply (Nat.mul_pos (by decide) (Nat.pow_pos pos)) short (rate b s h k)

end
end KnotRoundTrip.Next.Floor
