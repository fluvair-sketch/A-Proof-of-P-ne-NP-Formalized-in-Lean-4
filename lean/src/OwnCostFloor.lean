import OwnExponential
import OwnSharp

/-! A check against hidden time expansion. A rejected target
row by itself, together with INIT and all KEEP rows, already
charges the source with a lower bound at the selected scale. -/
namespace CoastlineQ.Own.Contest
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next
open Coast.Native (Bits clears)
open Quant
open scoped Classical
noncomputable section

variable {j : ℕ} (A : TM j) (x : Qualified A) {C : RawCircuit} {τ B t : ℕ}
    {T L : ℕ → ℕ}

theorem price_all (lock : Lock A x τ B)
    (test : ∀ r∈rows (packet A x), clears (machine A) (packet A x).w
      (packet A x).d (packet A x).cfg (packet A x).state C r) :
    B<C.encode.length := by
  have answer (r : Bits) (len : r.length=Shore.width (Shore.page A x.val)) :
      Shore.rawTest (Shore.page A x.val) C.encode r=[true] := by
    have v : r∈rows (packet A x) := by
      rw [Shore.packet_length,Shore.time_level] at len
      exact len
    have ok := test r v
    rw [Shore.worker,Shore.time_level]
    exact congrArg (fun b => [b]) ok
  apply lt_of_not_ge
  intro cheap
  apply lock.target C.encode cheap (fun r len _ => answer r len)
  apply answer
  rw [rowAt,Tag.length,Shore.packet_length,Shore.time_level]
  rfl

theorem price_one {u p : ℕ} (active : A.qstart≠A.qhalt)
    (rep : Motion.Repeats (Physical.model A).predict u p) (l : u≤length A x)
    (lock : Lock A x τ B) {f : Cfg j A.Q}
    (run : A.reachesIn t (A.initCfg ((family A).packet x)) f) (halt : A.halted f) :
    B<(Plain.price A u p*(length A x+t+1))^2 := by
  obtain ⟨C,_,pay,all⟩ := Plain.actual A x active rep l run halt
  exact (price_all A x (C:=C) lock all).trans_le pay

theorem floor {A : TM j} (active : A.qstart≠A.qhalt)
    (honest : Pace.Exact (question L) A T) (have_all : united A T L) :
    ∃ K N, 0<K ∧ ∀ n≥N, L n<(K*(n+T n+1))^2 := by
  obtain ⟨u,p,rep⟩ := Motion.eventual (Physical.model A).predict
  obtain ⟨N,g⟩ := have_all
  refine ⟨Plain.price A u p,max N u,by unfold Plain.price Plain.coeff;positivity,fun n l => ?_⟩
  obtain ⟨a,b⟩ := max_le_iff.mp l
  obtain ⟨x,_,len,target⟩ := (g n a).2 (List.replicate (spare A T n) false) List.length_replicate
  obtain ⟨f,r,stop,_⟩ := honest ((family A).packet x)
  change A.reachesIn (T (length A x)) _ _ at r
  have money := price_one A x active rep (b.trans_eq len.symm) target r stop
  rwa [len] at money

/-- A large allowance inevitably increases the actual running time.
This implication needs no assumption about P versus NP. -/
theorem pays {A : TM j} (active : A.qstart≠A.qhalt)
    (honest : Pace.Exact (question L) A T) (g : Growth.modest T)
    (cube : ∃ N, ∀ n≥N, n^3≤L n) (norm : Reset.marked A) :
    ∃ K N, 0<K ∧ ∀ n≥N, L n<K*(T n)^2 := by
  obtain ⟨K,N,p,small⟩ := floor active honest (gather A norm honest g cube)
  obtain ⟨J,m⟩ := cube
  refine ⟨(3*K)^2,max N (max J (9*K^2+1)),by positivity,fun n l => ?_⟩
  obtain ⟨a,b⟩ := max_le_iff.mp l
  obtain ⟨v,w⟩ := max_le_iff.mp b
  have lt := small n a
  have longer : n<T n := by
    by_contra! short
    apply Nat.not_le_of_lt lt
    calc
      _ ≤ (K*(3*n))^2 := Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (by omega)) _
      _ = (9*K^2)*n^2 := by ring
      _ ≤ n*n^2 := Nat.mul_le_mul_right _ (by omega)
      _ = n^3 := by ring
      _ ≤ _ := m n v
  apply lt.trans_le
  rw [←mul_pow,Nat.mul_comm 3 K,Nat.mul_assoc]
  exact Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (by omega)) _

theorem no_small_solver (dominates : ∀ K a : ℕ, ∃ H, ∀ n≥H, K*(n+1)^a≤L n) :
    question L∉Complexity.P := by
  intro fast
  obtain ⟨j,M,t,a,speed,norm,run⟩ := Pace.marked fast
  obtain ⟨H,ge⟩ := dominates 1 3
  have cub : ∃ N, ∀ n≥N, n^3≤L n :=
    ⟨H,fun n l => (Nat.pow_le_pow_left (Nat.le_succ n) _).trans (by simpa using ge _ l)⟩
  obtain ⟨K,N,_,lower⟩ := pays norm.1 run (Growth.poly speed) cub norm
  have poly : PolyBound (fun n => K*(t n)^2) := (PolyBound.const K).mul
    ((show PolyBound t from BigO.pow_polynomial_bound speed).pow 2)
  obtain ⟨k,b,high⟩ := poly.exists_mul_pow_bound
  obtain ⟨J,large⟩ := dominates k b
  exact Nat.not_le_of_lt (lower (max N J) (le_max_left ..))
    ((high _).trans (large _ (le_max_right ..)))

theorem compressed_outside (c : ℕ) (p : 0<c) : question (allowance c)∉Complexity.P := by
  apply no_small_solver
  intro K a
  obtain ⟨H,h⟩ := Growth.beats c p K a
  exact ⟨H,fun n l => (h n l).trans (Nat.le_add_left ..)⟩

theorem Fixed.not_fast {A : TM j} {c : ℕ} (h : Fixed j A T c) :
    ¬PolyBound T := by
  intro poly
  obtain ⟨k,r⟩ := poly.bigO
  have yes : question (allowance c)∈Complexity.P := by
    apply Set.mem_iUnion.mpr
    refine ⟨k,j,A,T,?_,r⟩
    intro x
    obtain ⟨f,p,v,_,a,b⟩ := h.honest x
    exact ⟨f,_,le_rfl,p,v,a,b⟩
  exact compressed_outside c h.positive yes

end
end CoastlineQ.Own.Contest
#print axioms CoastlineQ.Own.Contest.price_all
#print axioms CoastlineQ.Own.Contest.floor
#print axioms CoastlineQ.Own.Contest.pays
#print axioms CoastlineQ.Own.Contest.compressed_outside
#print axioms CoastlineQ.Own.Contest.Fixed.not_fast
