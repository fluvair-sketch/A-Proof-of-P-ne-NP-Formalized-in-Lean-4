import OwnTracePrice
import Complexitylib.Classes.Time

/-! Transfer from the padded evaluator to a deterministic
2^(K n) bound on the unpadded bit language, for a fixed K. -/
namespace CoastlineQ.Own.TracePrice
open Complexity Complexity.TM
open scoped Classical
noncomputable section

theorem exponential {L : Language} (h : L∈Complexity.P) :
    ∃ K : ℕ, 0<K ∧ {x | Expand.page 1 x∈L}∈DTIME (fun n => 2^(K*n)) := by
  obtain ⟨K,B,pos,_,alg⟩ := Expand.uniform h
  obtain ⟨j,A,T,u,_,r⟩ := alg 1 (by decide)
  refine ⟨K+K,by omega,j,A,T,?_,?_⟩
  · intro x
    obtain ⟨f,g,b,_,p,q⟩ := r x
    exact ⟨f,_,le_rfl,g,b,p,q⟩
  apply BigO.trans _ (BigO.const_mul_left (B*2^K) (BigO.refl _))
  apply BigO.of_le
  intro n
  change T n≤B*2^K*2^((K+K)*n)
  have len : n+2≤2^(n+1) := Nat.lt_two_pow_self
  apply (u n).trans
  rw [Nat.div_one]
  calc
    _ ≤ B*(2^(n+1))^K*2^(K*n) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left len _))
    _ = _ := by
      rw [←pow_mul,show (n+1)*K=K+K*n by ring,pow_add,Nat.add_mul,pow_add]
      ring

theorem huge {s : ℕ → ℕ} (small : PolyBound s) (c : ℕ) (pos : 0<c) :
    ∃ H, ∀ m≥H, s m≤tiny c m := by
  obtain ⟨K,a,h⟩ := small.exists_mul_pow_bound
  obtain ⟨N,g⟩ := Growth.beats (256*c) (by omega) K a
  exact ⟨N,fun m l => (h m).trans (g m l)⟩

theorem exponential_time (c : ℕ) (pos : 0<c)
    {K T : ℕ} {n : ℕ} (l : Contest.allowance c n<K*T^2)
    (size : 2*K≤2^(n/(2*c))) :
    2^(n/(4*c))<T := by
  by_contra! h
  have a : n/(2*c)+2*(n/(4*c))≤n/c := by
    apply (Nat.le_div_iff_mul_le pos).mpr
    have e := Nat.div_mul_le_self n (2*c)
    have f := Nat.div_mul_le_self n (4*c)
    rw [show n/(2*c)*(2*c)=2*(n/(2*c)*c) by ring] at e
    rw [show n/(4*c)*(4*c)=4*(n/(4*c)*c) by ring] at f
    rw [Nat.add_mul,Nat.mul_assoc 2]
    omega
  apply Nat.not_le_of_lt l
  calc
    _ ≤ 2^(n/(2*c))*(2^(n/(4*c)))^2 := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left h _)
    _ = 2^(n/(2*c)+2*(n/(4*c))) := by rw [←pow_mul,pow_add,Nat.mul_comm (n/(4*c)) 2]
    _ ≤ 2^(n/c) := Nat.pow_le_pow_right (by decide) a
    _ ≤ _ := Nat.le_add_left ..

theorem real_cost {j c : ℕ} {A : TM j} {T : ℕ → ℕ}
    (fixed : Contest.Fixed j A T c) :
    ∃ H, ∀ n≥H, 2^(n/(4*c))<T n ∧ T n≤2^(n/128) := by
  obtain ⟨K,N,_,p⟩ := Contest.pays fixed.mask.1 fixed.honest fixed.range
    (Contest.exceeds c fixed.positive) fixed.mask
  obtain ⟨H,g⟩ := Growth.beats (2*c) (Nat.mul_pos (by decide) fixed.positive) (2*K) 0
  obtain ⟨U,u⟩ := fixed.range
  refine ⟨max (max N H) U,fun n l => ?_⟩
  obtain ⟨a,b⟩ := max_le_iff.mp l
  obtain ⟨d,e⟩ := max_le_iff.mp a
  exact ⟨exponential_time c fixed.positive (p n d) (by simpa using g n e),u n b⟩

end
end CoastlineQ.Own.TracePrice
#print axioms CoastlineQ.Own.TracePrice.exponential
#print axioms CoastlineQ.Own.TracePrice.real_cost
