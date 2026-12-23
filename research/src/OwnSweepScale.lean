import OwnSweepHistory

/-! The segment length is proportional to the actual short-input
source time. Its exponential lower bound is necessary. The challenge
budget is a bound on each candidate separately. -/
namespace CoastlineQ.Own.Sweep
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next.Coast.Native (Bits)
open Quant Backward AllBack
open scoped Classical
noncomputable section

variable {j c : ℕ} (A : TM j) (q u v : (machine A).toTM.Q) {T L : ℕ → ℕ}

theorem pays (basis : Basis A q u v T L) (common : Common A q u v T L)
    (cube : ∃ H, ∀ n≥H, n^3≤L n) :
    ∃ K N, 0<K ∧ ∀ n≥N, L n<K*(T n)^2 := by
  obtain ⟨m,p,rep⟩ := Motion.eventual (Physical.model A).predict
  obtain ⟨N,g⟩ := common
  obtain ⟨H,h⟩ := cube
  let K := Plain.price A m p
  have pos : 0<K := by unfold K Plain.price Plain.coeff; positivity
  refine ⟨(3*K)^2,max (max N m) (max H (9*K^2+1)),by positivity,fun n l => ?_⟩
  obtain ⟨a,b⟩ := max_le_iff.mp l
  obtain ⟨l₁,l₂⟩ := max_le_iff.mp a
  obtain ⟨l₃,l₄⟩ := max_le_iff.mp b
  obtain ⟨x,_,e⟩ := (g n l₁).2 (List.replicate _ false) List.length_replicate
  obtain ⟨f,r,stop,_⟩ := basis.run ((family A).packet x)
  change A.reachesIn (T (length A x)) _ _ at r
  have price := Contest.price_one A x basis.norm.1 rep (l₂.trans_eq e.size.symm) e.author.endLock r stop
  rw [e.size] at price
  change L n<(K*(n+T n+1))^2 at price
  have longer : n<T n := by
    by_contra! short
    apply Nat.not_le_of_lt price
    calc
      _ ≤ (K*(3*n))^2 := Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (by omega)) _
      _ = (9*K^2)*n^2 := by ring
      _ ≤ n*n^2 := Nat.mul_le_mul_right _ (by omega)
      _ = n^3 := by ring
      _ ≤ _ := h n l₃
  apply price.trans_le
  rw [←mul_pow,Nat.mul_comm 3 K,Nat.mul_assoc]
  exact Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (by omega)) _

theorem cost_floor (pos : 0<c) (basis : Basis A q u v T (Contest.allowance c))
    (common : Common A q u v T (Contest.allowance c)) :
    ∃ H, ∀ n≥H, 2^(n/(4*c))<T n ∧ T n≤span j (T n) ∧ T n≤2^(n/128) := by
  obtain ⟨K,N,_,p⟩ := pays A q u v basis common (Contest.exceeds c pos)
  obtain ⟨H,g⟩ := Growth.beats (2*c) (Nat.mul_pos (by decide) pos) (2*K) 0
  obtain ⟨U,h⟩ := basis.gentle
  refine ⟨max (max N H) U,fun n l => ?_⟩
  obtain ⟨a,b⟩ := max_le_iff.mp l
  obtain ⟨d,e⟩ := max_le_iff.mp a
  have lower := TracePrice.exponential_time c pos (p n d) (by simpa using g n e)
  have high : 1<T n := lt_of_le_of_lt (Nat.two_pow_pos _) lower
  have count : T n-1≤(j+1)*(T n-1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos j)
  refine ⟨lower,?_,h n b⟩
  unfold span
  rw [Nat.mul_assoc]
  omega

def Priced (x : Qualified A) (T : ℕ → ℕ) (n c : ℕ) :=
  Entry A q u v x T n (Contest.allowance c n) ∧
  Time.ready j A≤length A x ∧
  (∃ g, TapeChoice A u x (zeroAt A T n) (span j (T n)) (reach c n) g) ∧
  Menu.support A q x (Menu.moment A T n) (reach c n) (reach c n) ∧
  ∀ k≤2^(n/(2*c)), Contest.penalty (length A x) k≤Contest.allowance c n

theorem priced (pos : 0<c) (basis : Basis A q u v T (Contest.allowance c)) :
    ∃ N, ∀ n≥N, 2^(n/(4*c))<T n ∧ T n≤span j (T n) ∧ T n≤2^(n/128) ∧
      3*n/4≤spare A T (Menu.pin q.val) u.val n ∧
      ∀ y : Bits, y.length=spare A T (Menu.pin q.val) u.val n →
      ∃ x : Qualified A, (family A).packet x=inputAt A T (Menu.pin q.val) u.val n y ∧
        Priced A q u v x T n c := by
  have common := gather A q u v basis (Contest.exceeds c pos)
  obtain ⟨V,depth⟩ := cost_floor A q u v pos basis common
  obtain ⟨k,M,filters⟩ := AllBack.pinned A basis.norm
  obtain ⟨K,grant⟩ := AllBack.room pos (constant A k)
  obtain ⟨J,sweep⟩ := AllBack.room pos (rate k factor 0)
  obtain ⟨H,fee⟩ := Contest.room pos
  obtain ⟨N,get⟩ := common
  refine ⟨max (max V J) (max (max M K) (max H (max N (Time.ready j A)))),fun n l => ?_⟩
  obtain ⟨a,o⟩ := max_le_iff.mp l
  obtain ⟨d,s⟩ := max_le_iff.mp a
  obtain ⟨a₀,u₀⟩ := max_le_iff.mp o
  obtain ⟨p,r⟩ := max_le_iff.mp a₀
  obtain ⟨f,g⟩ := max_le_iff.mp u₀
  obtain ⟨z,w⟩ := max_le_iff.mp g
  obtain ⟨free,chosen⟩ := get n z
  obtain ⟨low,spanBound,hi⟩ := depth n d
  refine ⟨low,spanBound,hi,free,fun y len => ?_⟩
  obtain ⟨x,word,e⟩ := chosen y len
  have wide := w.trans_eq e.size.symm
  obtain ⟨D,good,filter,small⟩ := filters x (p.trans_eq e.size.symm)
  exact ⟨x,word,e,wide,select A u x basis.live e.raw good small (by rw [e.size];exact sweep n s),
    Menu.paid A q x good filter small e.author wide (by rw [e.size];exact grant n r),
    by rw [e.size];exact fee n f⟩

end
end CoastlineQ.Own.Sweep
#print axioms CoastlineQ.Own.Sweep.pays
#print axioms CoastlineQ.Own.Sweep.cost_floor
#print axioms CoastlineQ.Own.Sweep.priced
