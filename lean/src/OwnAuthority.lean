import OwnFenceCost
import OwnAuthorTable
import OwnPublish
import OwnTraceTime

/-! Transfer from the observation cell to an actual changing
write, with the normalized source and the same original packet.
The state before the physical update carries a deferred ONE on
the last simulated tape and the stored source halt state. -/
namespace CoastlineQ.Own.Fence
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next.Coast.Native
open Quant Contest
open scoped Classical
noncomputable section

variable {j c : ℕ} (A : TM j) {T L : ℕ → ℕ}

theorem table (norm : Reset.marked A) (safe : Publish.Safe A) : TableValid A := by
  intro x
  exact ⟨Author.begin_ok A x norm.1,Author.law A safe.clean⟩

theorem trigger (norm : Reset.marked A) (safe : Publish.Safe A) :
    ∃ N, ∀ x : Qualified A, N≤length A x → ∀ C,
      candidate (packet A x) C → 4096*C.length≤Size.width (length A x) → Issued A x C :=
  actual A norm (table A norm safe)

theorem choose (eq : Complexity.P=Complexity.NP) :
    ∃ (j : ℕ) (A : TM j) (T : ℕ → ℕ) (c : ℕ), Fixed j A T c ∧ Publish.Safe A := by
  obtain ⟨K,B,pos,_,alg⟩ := Expand.uniform (padded eq)
  let c := 256*K
  have p : 0<c := by unfold c;omega
  obtain ⟨j,M,t,limit,_,run⟩ := alg c p
  rw [Contest.cast] at run
  let A := Publish.machine M
  let T := fun n => t n+4
  have active := Publish.marked M
  have h : Pace.Exact (question (Contest.allowance c)) A T := Publish.publish run
  have bound (n : ℕ) : T n≤(B+4)*(n+2)^K*2^(K*(n/c)) := by
    have old := limit n
    have wide : 1≤(n+2)^K*2^(K*(n/c)) := by
      change 0<_;positivity
    unfold T
    rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc 4]
    omega
  have price := Growth.expand pos (le_refl (256*K)) bound
  exact ⟨j+2,A,T,c,⟨p,h,active,price,gather A active h price (exceeds c p)⟩,Publish.safe M⟩

theorem slack (positive : 0<c) (k : ℕ) :
    ∃ N, ∀ n≥N, ∀ g≤2^(n/(4*c)),
      (8192*(g+k*(n+1)+n+1))^2≤Contest.allowance c n := by
  obtain ⟨H,h⟩ := Growth.beats (4*c) (by omega) (16384*(k+1)) 1
  refine ⟨H,fun n l g small => ?_⟩
  let b := n/(4*c)
  let v := 2^b
  have ample : 16384*(k+1)*(n+1)≤v := by simpa only [v,b,pow_one] using h n l
  have large : 16384≤v :=
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos k)).trans
      ((Nat.le_mul_of_pos_right _ (Nat.succ_pos n)).trans ample)
  have start : k*(n+1)+n+1≤v := by
    calc
      _ = (k+1)*(n+1) := by ring
      _ ≤ 16384*(k+1)*(n+1) := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by decide))
      _ ≤ _ := ample
  have cost : 8192*(g+k*(n+1)+n+1)≤v^2 := by
    change g≤v at small
    rw [pow_two]
    have sum : g+k*(n+1)+n+1≤2*v := by omega
    exact (Nat.mul_le_mul_left 8192 sum).trans
      ((show 8192*(2*v)=16384*v by ring).trans_le (Nat.mul_le_mul_right v large))
  have scale : b*4≤n/c :=
    (Nat.le_div_iff_mul_le positive).mpr (by
      rw [Nat.mul_assoc];exact Nat.div_mul_le_self ..)
  calc
    _ ≤ (v^2)^2 := Nat.pow_le_pow_left cost 2
    _ = 2^(b*4) := by change ((2^b)^2)^2=_; rw [←pow_mul,←pow_mul]
    _ ≤ 2^(n/c) := Nat.pow_le_pow_right (by decide) scale
    _ ≤ _ := Nat.le_add_left ..

theorem forced (fixed : Fixed j A T c) (safe : Publish.Safe A) :
    ∃ N, ∀ x : Qualified A, N≤length A x → ∀ τ,
      Lock A x τ (Contest.allowance c (length A x)) →
      ∀ C, candidate (packet A x) C → C.length≤2^(length A x/(4*c)) → Issued A x C := by
  obtain ⟨k,N,g⟩ := for_lock A (table A fixed.mask safe)
  obtain ⟨H,u⟩ := slack fixed.positive k
  refine ⟨max N H,fun x l τ lock C ok fee => ?_⟩
  obtain ⟨a,b⟩ := max_le_iff.mp l
  exact g x a τ _ lock C ok (u _ b _ fee)

end
end CoastlineQ.Own.Fence
#print axioms CoastlineQ.Own.Fence.trigger
#print axioms CoastlineQ.Own.Fence.choose
#print axioms CoastlineQ.Own.Fence.forced
