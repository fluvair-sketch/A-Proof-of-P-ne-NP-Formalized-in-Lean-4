import QMany
import IContrast

/-! Multiplicity of the observable charges. These are sums over
ordered off-diagonal data pairs, not many addresses on a single
fixed instance. -/
namespace KnotRoundTrip.Next.Floor
open Complexity BarrierRoundTrip Finset
open Inside (Data cuts populationSize)
open Register (Gate)
open Thread (Built)
open Plain (sound)
open scoped Classical
noncomputable section
attribute [local irreducible] print
variable {k n : ℕ} {M : TM n} {T S : ℕ → ℕ} {g : W → W} {D : Gate}

def across (f : W → ℕ) (k : ℕ) :=
  ∑ u : Data k, ∑ v : Data k, if u=v then 0 else f (data u v)
def gap (g : W → W) (D : Gate) (x : W) := Plain.price x (g x) (D x)-1
def det (g : W → W) (D : Gate) (x : W) :=
  (JointLink.linked JointLink.Y x (g x) (D x)).natAbs
def eighth (g : W → W) (D : Gate) (x : W) :=
  48*(TwistWord.surplus x (g x) D).card^2

theorem coefficient (b : ∀ y, Built y (g y)) (s : ∀ y, sound y (g y) (D y))
    (u v : Data k) (i : Weave.OddCube.Corner) :
    let x := data u v
    Jones.Laurent.Coefficient (TwistWord.gain x (g x) D i) (-((eighth g D x):ℤ)) := by
  let x := data u v
  have t := (Complexity.SAT.ThreeSAT.mem_language_iff_witness x).mpr
    ⟨[],blank (Inside.blank u v)⟩
  have r := (TwistWord.exact (b x) (s x) t i).2.2.2.2.1
  simpa [eighth,neg_mul] using r

theorem weighted (b : ∀ y, Built y (g y)) (s : ∀ y, sound y (g y) (D y))
    (k m : ℕ) (f : W → ℕ)
    (fee : ∀ u v : Data k, Witnessed g D (Inside.source u v) → m≤f (data u v)) :
    m*events g D k ≤ across f k := by
  unfold events Inside.Comparisons.count across
  rw [mul_sum]
  refine sum_le_sum fun u _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun v _ => ?_
  by_cases r : Witnessed g D (Inside.source u v)
  · rw [ite_eq_left r,ite_eq_right ((witness_iff b s _ _).mp r).1,mul_one]
    exact fee u v r
  rw [ite_eq_right r,mul_zero];exact Nat.zero_le _

theorem totals (b : ∀ y, Built y (g y)) (s : ∀ y, sound y (g y) (D y))
    (h : M.DecidesInTimeSpace (allow D) T S) (pos : 0<k) {d : ℕ}
    (short : Multiple.exponent M (S (overall k))*T (overall k)+d*cuts k≤64*k^7) :
    let E := populationSize k*(2^d-1)
    E ≤ across (gap g D) k ∧ 8*E ≤ across (det g D) k ∧
      24*E ≤ across (eighth g D) k := by
  have m := many b s h pos short
  refine ⟨m.trans (weighted b s k 2 _ ?_),?_,?_⟩
  · intro u v r
    have t := r.cost
    unfold gap data
    omega
  · apply (Nat.mul_le_mul_left 8 m).trans
    rw [←mul_assoc]
    refine weighted b s k 16 _ ?_
    intro u v r
    have t := r.joint
    unfold det data
    omega
  apply (Nat.mul_le_mul_left 24 m).trans
  rw [←mul_assoc]
  refine weighted b s k 48 _ ?_
  intro u v r
  have e : 0<(TwistWord.surplus (data u v) (g (data u v)) D).card :=
    card_pos.mpr ⟨_,r.wrong⟩
  exact Nat.le_mul_of_pos_right _ (Nat.pow_pos e)

end
end KnotRoundTrip.Next.Floor
