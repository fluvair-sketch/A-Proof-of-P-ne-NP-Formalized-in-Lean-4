import OwnLocked
import OwnExpand

/-! Conditional exchange at a *single actual time*. The program
and rate are selected before every polynomial degree. The resulting
source machine has an expanded running time, recorded here, and
is not asserted to be a polynomial decider for Q. -/
namespace CoastlineQ.Own.Contest
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open Coast.Native (Bits)
open Quant
open scoped Classical
noncomputable section

def allowance (c n : ℕ) := 2*n+2+2^(n/c)

theorem cast (c : ℕ) :
    {z | Expand.page c z∈expanded}=question (allowance c) := by
  ext z
  change job (Expand.page c z).length (pairFst (Expand.page c z)) ↔ job (allowance c z.length) z
  rw [Expand.left,Expand.size,allowance]

theorem exceeds (c : ℕ) (p : 0<c) : ∃ H, ∀ n≥H, n^3≤allowance c n := by
  obtain ⟨H,v⟩ := Growth.beats c p 1 3
  refine ⟨H,fun n l => ?_⟩
  have t := v n l
  rw [one_mul] at t
  exact (Nat.pow_le_pow_left (Nat.le_succ n) 3).trans (t.trans (Nat.le_add_left ..))

structure Fixed (j : ℕ) (A : TM j) (T : ℕ → ℕ) (c : ℕ) : Prop where
  positive : 0<c
  honest : Pace.Exact (question (allowance c)) A T
  mask : Reset.marked A
  range : Growth.modest T
  share : united A T (allowance c)

theorem exponential (collapse : Complexity.P=Complexity.NP) :
    ∃ (j : ℕ) (A : TM j) (T : ℕ → ℕ) (c : ℕ), Fixed j A T c := by
  obtain ⟨K,B,pos,_,build⟩ := Expand.uniform (padded collapse)
  let c := 256*K
  have good : 0<c := by unfold c;omega
  obtain ⟨j,A,T,upper,mask,h⟩ := build c good
  rw [cast] at h
  have gentle := Growth.expand pos (by exact le_rfl : 256*K≤c) upper
  exact ⟨j,A,T,c,good,h,mask,gentle,gather A mask h gentle (exceeds c good)⟩

theorem room {c : ℕ} (p : 0<c) :
    ∃ H, ∀ n≥H, ∀ r≤2^(n/(2*c)), penalty n r≤allowance c n := by
  obtain ⟨H,h⟩ := Growth.beats (2*c) (by omega) 32768 2
  refine ⟨H,fun n l r fee => ?_⟩
  let k := n/(2*c)
  let E := 2^k
  have v : 32768*(n+1)^2≤E := h n l
  have ge : 32768≤E := by
    apply le_trans _ v
    exact Nat.le_mul_of_pos_right _ (by positivity)
  have count : k+k≤n/c := (Nat.le_div_iff_mul_le p).mpr (by
    rw [show (k+k)*c=k*(2*c) by ring]
    exact Nat.div_mul_le_self ..)
  calc
    penalty n r ≤ 32768*E := by unfold penalty;change r≤E at fee;omega
    _ ≤ E*E := Nat.mul_le_mul_right _ ge
    _ = 2^(k+k) := (pow_add ..).symm
    _ ≤ 2^(n/c) := Nat.pow_le_pow_right (by decide) count
    _ ≤ _ := Nat.le_add_left .. 

variable {j : ℕ} {A : TM j} {T : ℕ → ℕ} {c : ℕ}

def Collision (A : TM j) (x : Qualified A) (τ m : ℕ) :=
  ∃ z, Instant.Event A x τ z ∧ Instant.seen A z≠ink ∧
    Instant.queryAt A x τ (Instant.seen A z)≠Time.word A (length A x) τ ∧
    ∀ C, candidate (packet A x) C → C.encode.length≤m →
      Binary.observe C (Instant.queryAt A x τ (Instant.seen A z))=true ∧
      Binary.observe C (Time.word A (length A x) τ)=true

theorem collide {x : Qualified A} {τ m B : ℕ}
    (lock : Lock A x τ B) (len : Time.ready j A≤length A x)
    (fee : penalty (length A x) m≤B) : Collision A x τ m := by
  obtain ⟨z,event,diff,truth⟩ := lock.read
  have ne := (Instant.true_pair A x event len).2.2
  refine ⟨z,event,diff,ne,fun C ok cheap => ⟨truth C ok,lock.pair C ok ?_⟩⟩
  apply le_trans _ fee
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right cheap _)

/-- The time is chosen from length only, before the free suffix,
the electronics or any adaptive selection of them. -/
def uniform (A : TM j) (T g : ℕ → ℕ) :=
  ∃ N, ∀ n≥N, n/2≤spare A T n ∧
    ∀ y : Bits, y.length=spare A T n →
    ∃ x : Qualified A, (family A).packet x=inputAt A T n y ∧ length A x=n ∧
      Collision A x (elapsed A T n-5) (g n)

theorem Fixed.every (h : Fixed j A T c) :
    uniform A T (fun n => 2^(n/(2*c))) := by
  obtain ⟨N,get⟩ := h.share
  obtain ⟨H,v⟩ := room h.positive
  refine ⟨max N (max H (Time.ready j A)),fun n l => ?_⟩
  obtain ⟨a,b⟩ := max_le_iff.mp l
  obtain ⟨s,r⟩ := max_le_iff.mp b
  obtain ⟨w,f⟩ := get n a
  refine ⟨w,fun y t => ?_⟩
  obtain ⟨x,e,z,q⟩ := f y t
  refine ⟨x,e,z,collide q (r.trans_eq z.symm) ?_⟩
  rw [z]
  exact v n s _ le_rfl

theorem shrink {f g : ℕ → ℕ} (h : uniform A T f)
    (cheap : ∃ H, ∀ n≥H, g n≤f n) : uniform A T g := by
  obtain ⟨N,get⟩ := h
  obtain ⟨H,v⟩ := cheap
  refine ⟨max N H,fun n l => ?_⟩
  obtain ⟨a,b⟩ := max_le_iff.mp l
  obtain ⟨w,f⟩ := get n a
  refine ⟨w,fun y t => ?_⟩
  obtain ⟨x,e,p,z,u,q,r,test⟩ := f y t
  exact ⟨x,e,p,z,u,q,r,fun D ok low => test D ok (low.trans (v n b))⟩

theorem Fixed.poly (h : Fixed j A T c) {g : ℕ → ℕ} (p : PolyBound g) : uniform A T g := by
  obtain ⟨K,a,v⟩ := p.exists_mul_pow_bound
  obtain ⟨H,r⟩ := Growth.beats (2*c) (Nat.mul_pos (by decide) h.positive) K a
  exact shrink h.every ⟨H,fun n l => (v n).trans (r n l)⟩

theorem across (collapse : Complexity.P=Complexity.NP) :
    ∃ (j : ℕ) (A : TM j) (T : ℕ → ℕ) (c : ℕ), Fixed j A T c ∧
      uniform A T (fun n => 2^(n/(2*c))) ∧ ∀ g, PolyBound g → uniform A T g := by
  obtain ⟨k,M,t,b,h⟩ := exponential collapse
  exact ⟨k,M,t,b,h,h.every,fun _ hg => h.poly hg⟩

end
end CoastlineQ.Own.Contest
#print axioms CoastlineQ.Own.Contest.exponential
#print axioms CoastlineQ.Own.Contest.Fixed.every
#print axioms CoastlineQ.Own.Contest.across
