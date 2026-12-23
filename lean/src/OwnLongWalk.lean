import OwnBackTree
import OwnLineageWalk
import OwnTraceTime

/-! Use the exponentially priced, tagged family of the same
original classifier. An exponential length chain and a single
time are fixed BEFORE arbitrary choices of low-price circuits.
No claim is made that the local history is a true run. -/
namespace CoastlineQ.Own.AllBack
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next.Coast.Native
open Quant Contest Backward
open scoped Classical
noncomputable section

def reach (c n : ℕ) := 2^(n/(16*c))

theorem room {c} (positive : 0<c) (K : ℕ) :
    ∃ J, ∀ n≥J, (K*total n (reach c n) (reach c n))^2≤Contest.allowance c n := by
  obtain ⟨J,h⟩ := Growth.beats (16*c) (by omega) (65*K+1) 1
  refine ⟨J,fun n l => ?_⟩
  let b := n/(16*c)
  let v := reach c n
  have high : (65*K+1)*(n+1)≤v := by simpa only [pow_one,v,reach] using h n l
  have big : n+1≤v := (Nat.le_mul_of_pos_left _ (by omega)).trans high
  have small : 65*K≤v := (Nat.le_succ _).trans ((Nat.le_mul_of_pos_right _
    (Nat.succ_pos _)).trans high)
  have m : total n v v≤65*v^6 := by
    have a : n+1≤v^6 := big.trans
      (by simpa using Nat.pow_le_pow_right (by omega : 0<v) (by decide : 1≤6))
    have u : (v+1)^5*(v+1)≤64*v^6 := by
      rw [←pow_succ]
      apply (Nat.pow_le_pow_left (by omega : v+1≤2*v) 6).trans
      rw [mul_pow,show (2:ℕ)^6=64 by decide]
    unfold total
    omega
  have p : K*total n v v≤v^7 := by
    apply (Nat.mul_le_mul_left K m).trans
    rw [←Nat.mul_assoc,Nat.mul_comm K 65,pow_succ' v 6]
    exact Nat.mul_le_mul_right _ small
  have k : b*14≤n/c := by
    apply (Nat.le_div_iff_mul_le positive).mpr
    have z : b*(16*c)≤n := Nat.div_mul_le_self .. 
    rw [←Nat.mul_assoc] at z
    exact (Nat.mul_le_mul_right c (Nat.mul_le_mul_left b (by decide : 14≤16))).trans z
  calc
    _ ≤ (v^7)^2 := Nat.pow_le_pow_left p _
    _ = 2^(b*14) := by change ((2^b)^7)^2=_;rw [←pow_mul,←pow_mul]
    _ ≤ 2^(n/c) := Nat.pow_le_pow_right (by decide) k
    _ ≤ _ := Nat.le_add_left ..

variable {j c : ℕ} {A : TM j} {x : Qualified A} {T : ℕ → ℕ}

theorem gate {n} {C : RawCircuit} (large : 4≤reach c n)
    (size : C.encode.length≤reach c n) : tally C≤reach c n := by
  have s := Nat.sqrt_le' (2*C.encode.length)
  unfold tally
  by_contra! no
  have h := Nat.pow_le_pow_left (by omega : reach c n≤Nat.sqrt (2*C.encode.length)) 2
  nlinarith

abbrev Walk (A : TM j) (x : Qualified A) (τ H b : ℕ) :=
  Lineage.Walk (packet A x) (jointly (packet A x) b) τ H
    (high (verdictAddr j)) ⟨Park.header A,ink⟩

theorem unavoidable {τ n : ℕ} (big : 4≤reach c n)
    (W : Walk A x τ (reach c n) (reach c n)) (s : Fin 2) (i : ℕ) (l : i≤reach c n) :
    (W.node s i).location=high (verdictAddr j) s ∧
    ¬(W.node s i).n.real (τ-i) (W.node s i).a ∧
    ∀ C : RawCircuit, candidate (packet A x) C → C.encode.length≤reach c n →
      (W.node s i).n.key (τ-i) (W.node s i).a∈allowed C := by
  have u := W.valid s i l
  exact ⟨W.loc s i l,u.bad,fun _ ok price => u.admitted _ ok (gate big price)⟩

def strong (A : TM j) (T : ℕ → ℕ) (c : ℕ) :=
  ∃ N, ∀ n≥N, 4≤reach c n ∧ n/2≤spare A T n ∧
    ∀ y : Bits, y.length=spare A T n →
    ∃ x : Qualified A, (family A).packet x=inputAt A T n y ∧ length A x=n ∧
      Lock A x (elapsed A T n-5) (Contest.allowance c n) ∧
      support A x (elapsed A T n-5) (reach c n) (reach c n) ∧
      evidence A x (elapsed A T n-5) (reach c n) (reach c n)

theorem common (h : Fixed j A T c) : strong A T c := by
  obtain ⟨K,N,get⟩ := priced A h.mask
  obtain ⟨J,cost⟩ := room h.positive K
  obtain ⟨M,select⟩ := h.share
  obtain ⟨L,w⟩ := Growth.beats (16*c) (Nat.mul_pos (by decide) h.positive) 4 0
  refine ⟨max (max N J) (max M L),fun n l => ?_⟩
  have a : N≤n := (le_max_left ..).trans ((le_max_left ..).trans l)
  have b : J≤n := (le_max_right ..).trans ((le_max_left ..).trans l)
  have d : M≤n := (le_max_left ..).trans ((le_max_right ..).trans l)
  have e : L≤n := (le_max_right ..).trans ((le_max_right ..).trans l)
  obtain ⟨p,k⟩ := select n d
  refine ⟨by simpa only [pow_zero,mul_one,reach] using w n e,p,fun y size => ?_⟩
  obtain ⟨z,x,u,held⟩ := k y size
  exact ⟨z,x,u,held,get z (a.trans_eq u.symm) _ _ _ _ held (by rw [u];exact cost n b)⟩

theorem main (collapse : Complexity.P=Complexity.NP) :
    ∃ (j : ℕ) (A : TM j) (T : ℕ → ℕ) (c : ℕ), Fixed j A T c ∧ strong A T c ∧
      ∃ H, ∀ n≥H, 2^(n/(4*c))<T n ∧ T n≤2^(n/128) := by
  obtain ⟨j,A,T,c,h⟩ := Contest.exponential collapse
  exact ⟨j,A,T,c,h,common h,TracePrice.real_cost h⟩

end
end CoastlineQ.Own.AllBack
#print axioms CoastlineQ.Own.AllBack.main
#print axioms CoastlineQ.Own.AllBack.unavoidable
