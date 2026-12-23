import LevelRaw

/-! A logarithmic field suffices for a polynomial observation window.
Here r is a fixed exponent. d hides any fixed power of the log. -/
namespace KnotRoundTrip.Next.Shore.Level
open Complexity Complexity.TM Complexity.CircuitCode
open Coast.Native
open Slim (openAt transfers scale)
open PNPBlueprint.ClockDescent.BinaryClock (log_poly_eventually_linear)
open Stretch (series admitted)
open scoped Classical
noncomputable section
variable {D : TMDesc} {n w u H r c k d j B : ℕ} {M : TM 1} {z : Bits}

def depth (r n : ℕ) := (r+2)*(n.size+1)
def fee (r : ℕ) := 2048*(r+4)+300
def light (r c d n H : ℕ) := n+H+1≤c*(n.size+1)^d*n^r

theorem absorb (c d : ℕ) : ∃ m, ∀ n≥m, c*(n.size+1)^d≤n := by
  obtain ⟨m,h⟩ := log_poly_eventually_linear (2*c) d
  refine ⟨m+1,fun n p => ?_⟩
  have t := h n (by omega)
  rw [Nat.mul_assoc] at t;omega

theorem field (m : c*(n.size+1)^d≤n) (h : light r c d n H) :
    n+1+H<2^(depth r n) := by
  rw [show n+1+H=n+H+1 by omega]
  calc
    _ ≤ _ := h
    _ ≤ n*n^r := Nat.mul_le_mul_right _ m
    _ = n^(r+1) := by ring
    _ < (2^n.size)^(r+1) := Nat.pow_lt_pow_left (Nat.lt_size_self n) (by omega)
    _ ≤ 2^(depth r n) := by
      rw [←Nat.pow_mul];apply Nat.pow_le_pow_right (by decide)
      unfold depth;nlinarith

theorem cost (r n H : ℕ) :
    Coast.Table.price (Coast.Native.width (2*n+3))
      (Slim.count (2*n+3) (depth r n) H)≤2*(fee r*(n.size+1)*(n+H+1))^2 := by
  let W := Coast.Native.width (2*n+3)
  let G := Slim.count (2*n+3) (depth r n) H
  have l : W+G+2≤fee r*(n.size+1)*(n+H+1) := by
    have z : W+64*(2*n+3+1)+2≤300*(n.size+1)*(n+H+1) := by
      unfold W Coast.Native.width;nlinarith
    have v : depth r n+2≤(r+4)*(n.size+1) := by unfold depth;nlinarith
    have q := Nat.mul_le_mul (Nat.mul_le_mul_left 2048
      (show H+1≤n+H+1 by omega)) v
    unfold G Slim.count fee
    nlinarith
  refine le_trans (b:=2*(W+G+2)^2) ?_ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left l _))
  change Coast.Table.price W G ≤ _
  unfold Coast.Table.price;nlinarith

theorem fits (h : light r c d n H)
    (g : 2*(fee r*c)^2*(n.size+1)^((d+1)*2)≤n) :
    2*(fee r*(n.size+1)*(n+H+1))^2 ≤ n^(2*r+1) := by
  calc
    _ ≤ 2*(fee r*(n.size+1)*(c*(n.size+1)^d*n^r))^2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ h) 2)
    _ = 2*(fee r*c)^2*(n.size+1)^((d+1)*2)*n^(2*r) := by
      rw [Nat.pow_mul _ (d+1),Nat.pow_succ _ d,Nat.mul_comm 2 r,Nat.pow_mul n];ring
    _ ≤ n*n^(2*r) := Nat.mul_le_mul_right _ g
    _ = _ := by rw [Nat.mul_comm,←Nat.pow_succ]

theorem numeric (r c d w : ℕ) :
    ∃ m, ∀ n≥m, ∀ H, light r c d n H →
      w<depth r n ∧ n+1+H<2^(depth r n) ∧ depth r n+1≤2*n+3 ∧
      Coast.Table.price (Coast.Native.width (2*n+3)) (Slim.count (2*n+3) (depth r n) H)
        ≤ n^(2*r+1) := by
  obtain ⟨s,p⟩ := absorb c d
  obtain ⟨t,q⟩ := absorb (r+2) 1
  obtain ⟨j,k⟩ := absorb (2*(fee r*c)^2) ((d+1)*2)
  refine ⟨max (max s t) (max j (2^w)),fun n l H h => ?_⟩
  have g := Nat.lt_size.mpr (show 2^w≤n by omega)
  have v := q n (by omega)
  rw [Nat.pow_one] at v
  refine ⟨?_,field (p _ (by omega)) h,?_,(cost _ _ _).trans (fits h (k _ (by omega)))⟩
  · unfold depth;nlinarith
  unfold depth;omega

theorem eventual (r c d w : ℕ) :
    ∃ m, ∀ (D : TMDesc), D.w≤w → m≤N D → ∀ H, light r c d (N D) H →
      shortEnough D H (2*r+1) (depth r (N D)) := by
  obtain ⟨m,t⟩ := numeric r c d w
  refine ⟨m,fun D h j H l => ?_⟩
  obtain ⟨u,f⟩ := t _ j _ l
  exact ⟨lt_of_le_of_lt h u,f⟩

end
end KnotRoundTrip.Next.Shore.Level
