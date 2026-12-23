import DTime

/-! At almost every diagonal pair a superlinear physical time is
needed unless we already have a true off-diagonal extra rejection.
No separation hypothesis and no asymptotic hiding of the state count. -/
namespace KnotRoundTrip.Next.Inside
open Complexity BarrierRoundTrip
open PNP.ClockBridge
open Register (Gate)
open Thread (Built)
open Plain (sound)
open Tape (accepts realizes)
open scoped Classical
noncomputable section

def depth (M : OneHead) (k : ℕ) := k^3/(2*(M.states+1))
def saving (k : ℕ) := k^3/4

theorem slack {k : ℕ} (h : 6 ≤ k) : 6+4*k ≤ k^3/4 := by
  have a := Nat.pow_le_pow_left h 2
  have b := Nat.mul_le_mul_right k a
  rw [show k^3=k^2*k from pow_succ _ _]
  omega

theorem bound {k : ℕ} (h : 6 ≤ k) (M : OneHead) :
    amount M k (depth M k) * 2^saving k ≤ 2^(k^3) := by
  have a : cuts k ≤ 2^(6+4*k) := by
    have l := Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=k)).le 4
    unfold cuts
    rw [pow_add,mul_comm 4 k,pow_mul]
    exact Nat.mul_le_mul_left (2^6) l
  have r : (M.states+1)^depth M k ≤ 2^((M.states+1)*depth M k) := by
    rw [pow_mul];exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
  have e : 2*((M.states+1)*depth M k) ≤ k^3 := by
    rw [←mul_assoc];exact Nat.mul_div_le _ _
  apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul a r)).trans
  rw [←pow_add,←pow_add]
  have c := slack h
  apply Nat.pow_le_pow_right (by decide)
  unfold saving;omega

theorem speed {k : ℕ} (pos : 0<k) {M : OneHead} {u : Data k} (e : slow M (depth M k) u)
    {r : ℕ} (stop : accepts M (M.start (query u u)) r) :
    32*k^7 < (M.states+1)*r := by
  have l := (e.2 r stop).2.1
  have f : k^3<2*(M.states+1)*(depth M k+1) :=
    Nat.lt_mul_div_succ _ (by omega)
  have h := Nat.mul_lt_mul_of_pos_left f (show 0<32*k^4 from
    Nat.mul_pos (by decide) (Nat.pow_pos pos))
  calc
    _ = 32*k^4*k^3 := by ring
    _ < 32*k^4*(2*(M.states+1)*(depth M k+1)) := h
    _ = (M.states+1)*(cuts k*(depth M k+1)) := by unfold cuts;ring
    _ ≤ _ := Nat.mul_le_mul_left _ l

variable {g : W → W} {D : Gate} {M : OneHead}

def heavy (M : OneHead) (k : ℕ) (u : Data k) :=
  (∃ r, accepts M (M.start (query u u)) r) ∧
  ∀ r, accepts M (M.start (query u u)) r → 32*k^7 < (M.states+1)*r

theorem dichotomy (k : ℕ) (h : 6 ≤ k) (b : ∀ x, Built x (g x))
    (s : ∀ x, sound x (g x) (D x)) (impl : realizes M D) :
    signal g D k ∨
    ∃ E : Finset (Data k), E.card*2^saving k ≤ 2^(k^3) ∧
      (∀ u∉E, heavy M k u) ∧ (∃ u, heavy M k u) := by
  rcases physical (by omega : 0<k) b s impl (depth M k) with t|⟨a,c,l⟩
  · exact .inl t
  have w := bound h M
  have high (u : Data k) (j : u∉easy M k (depth M k)) : heavy M k u :=
    ⟨(c _ j).1,fun _ v => speed (by omega) (c _ j) v⟩
  refine Or.inr ⟨_,(Nat.mul_le_mul_right _ a).trans w,high,?_⟩
  have pos : 0<saving k := by unfold saving;have := slack h;omega
  have t : 1<2^saving k := lt_of_le_of_lt pos Nat.lt_two_pow_self
  have small : amount M k (depth M k)<2^(k^3) := by
    by_contra! no
    exact not_lt_of_ge ((Nat.mul_le_mul_right _ no).trans w)
      (by simpa using Nat.mul_lt_mul_of_pos_left t (Nat.two_pow_pos (k^3)))
  obtain ⟨u,v⟩ := Finset.card_pos.mp
    (show 0 < (Finset.univ.filter fun u : Data k => slow M (depth M k) u).card by omega)
  have q := (Finset.mem_filter.mp v).2
  exact ⟨u,q.1,fun _ a => speed (by omega) q a⟩

theorem linear (b : ∀ x, Built x (g x)) (s : ∀ x, sound x (g x) (D x))
    (impl : realizes M D) (K : ℕ)
    (fast : ∀ (k : ℕ) (u : Data k), ∃ r≤K*(query u u).length,
        accepts M (M.start (query u u)) r) (N : ℕ) :
    ∃ k≥N, signal g D k := by
  let k := 6+N+(M.states+1)*K*6808
  have big : 6 ≤ k := by unfold k;omega
  refine ⟨k,by unfold k;omega,?_⟩
  rcases dichotomy k big b s impl with t|⟨_,_,_,u,_,j⟩
  · exact t
  obtain ⟨r,l,h⟩ := fast k u
  rw [length] at l
  have size := l.trans (Nat.mul_le_mul_left _ (maximum k (by omega)))
  have q : (M.states+1)*K*6808 ≤ k := by unfold k;omega
  have t : k ≤ 32*k^3 := by have := slack big;omega
  apply (not_lt_of_ge _ (j r h)).elim
  calc
    _ ≤ (M.states+1)*(K*(6808*k^4)) := Nat.mul_le_mul_left _ size
    _ = (M.states+1)*K*6808*k^4 := by ring
    _ ≤ 32*k^3*k^4 := Nat.mul_le_mul_right _ (q.trans t)
    _ = _ := by ring

end
end KnotRoundTrip.Next.Inside
