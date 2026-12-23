import ISeam
import MStandard

/-! A lower bound at this particular length for any language
separating the diagonal from all off-diagonal queries. A standard TM
has the entire printed input from the beginning. -/
namespace KnotRoundTrip.Next.Floor
open Complexity Complexity.SAT PNP.ClockBridge
open Inside (Data cuts populationSize population)
open Multiple (exponent)
open Ports (Bits)
open Finset
open scoped Classical
noncomputable section
attribute [local irreducible] print
variable {k b n N : ℕ} {t : Bits} {L : Language} {M : TM n} {S T : ℕ → ℕ}

def low (M : TM n) (T S : ℕ → ℕ) (N k : ℕ) :=
  exponent M (S N)*T N<64*k^7

theorem time_border (h : M.DecidesInTimeSpace L T S)
    (size : ∀ u v : Data k, (tested t u v).length=N)
    (diag : ∀ u : Data k, tested t u u∉L)
    (off : ∀ u v : Data k, u≠v → tested t u v∈L) :
    64*k^7 ≤ exponent M (S N)*T N := by
  obtain ⟨P,a,f⟩ := Multiple.fixed_length h N
  have each (u : Data k) : ∃ j, j≤T N ∧ Tape.accepts P (P.start (tested t u u)) j := by
    obtain ⟨j,c,e⟩ := f _ (size u u)
    rw [decide_eq_true (diag u)] at e
    exact ⟨j,c,e⟩
  choose time cap ok using each
  have safe (u v : Data k) (r : ℕ) (e : Tape.accepts P (P.start (tested t u v)) r) : u=v := by
    obtain ⟨_,_,g⟩ := f _ (size u v)
    exact not_not.mp (mt (off u v) (of_decide_eq_true (Tape.consistent g e)))
  have e := Inside.priced (tested t) (boundary k) (once k) (splice P t) (time:=time) ok safe
  have q := Inside.from_bits ((Nat.le_succ _).trans a) e
  rw [show k^3*cuts k=64*k^7 by unfold cuts;ring] at q
  have lim : (∑ u,time u)≤populationSize k*T N := by
    have v := sum_le_sum (s:=univ) fun u _ => cap u
    simpa only [sum_const,nsmul_eq_mul,Nat.cast_id,card_univ,population,populationSize] using v
  have z := q.trans (Nat.mul_le_mul_left _ lim)
  rw [mul_left_comm (exponent _ _)] at z
  exact Nat.le_of_mul_le_mul_left z (Nat.two_pow_pos _)

theorem some_error (h : M.DecidesInTimeSpace L T S)
    (size : ∀ u v : Data k, (tested t u v).length=N)
    (diag : ∀ u : Data k, tested t u u∉L) (cheap : low M T S N k) :
    ∃ u v : Data k, u≠v ∧ tested t u v∉L := by
  by_contra! clean
  exact not_lt_of_ge (time_border h size diag clean) cheap

theorem as_power (M : TM n) (T S : ℕ → ℕ) (cap : N≤14300*k^4)
    (high : 64*k^7 ≤ exponent M (S N)*T N) :
    (64:ℕ)^4*N^7 ≤ 14300^7*(Multiple.constant M*((S N+1)*T N))^4 := by
  have bound : 64*k^7 ≤ Multiple.constant M*((S N+1)*T N) := by
    rw [←mul_assoc]
    exact high.trans (Nat.mul_le_mul_right _ (Multiple.linear M _))
  calc
    _ ≤ 64^4*(14300*k^4)^7 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left cap _)
    _ = 14300^7*(64*k^7)^4 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bound _)

end
end KnotRoundTrip.Next.Floor
