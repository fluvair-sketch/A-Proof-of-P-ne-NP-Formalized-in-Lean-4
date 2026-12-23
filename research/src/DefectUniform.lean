import DefectPrice
import PositiveKernel
import JointDiagonal
import Complexitylib.Classes.P.BoundedQuant

/-! A single P language realizes all sizes of the full-price tensor.
The arbitrary-source language is tracked separately. -/
namespace DefectTensor
open Complexity BarrierRoundTrip
open BarrierRoundTrip.Stars (W)
open BarrierRoundTrip.Shores (SAT3 repeated)
open scoped Classical
noncomputable section

def encode {n : ℕ} (u v w : Axis n) : W :=
  pair (List.ofFn u) (pair (List.ofFn v) (List.ofFn w))

def readAt (x : W) (i : ℕ) := x[i]?.getD false
def collision (z : W) := ∃ i < (pairFst z).length,
    (readAt (pairFst z) i = true ∧ readAt (pairFst (pairSnd z)) i = true) ∧
    readAt (pairSnd (pairSnd z)) i = true

theorem collision_fp : FPPred collision := by
  have idx := UnaryFn.length pairSnd_mem_FP
  have a := mem_FP_comp pairFst_mem_FP pairFst_mem_FP
  have bc := mem_FP_comp pairFst_mem_FP pairSnd_mem_FP
  have b := mem_FP_comp bc pairFst_mem_FP
  have c := mem_FP_comp bc pairSnd_mem_FP
  have check := ((FPPred.getBit a idx).and (FPPred.getBit b idx)).and (FPPred.getBit c idx)
  apply (FPPred.exists_lt (UnaryFn.length pairFst_mem_FP) check).of_iff
  intro z
  simp only [collision, readAt,Function.comp_apply,pairFst_pair,pairSnd_pair,List.length_replicate]

theorem access {n : ℕ} (u : Axis n) (i : ℕ) (h : i < n) :
    readAt (List.ofFn u) i = u ⟨i,h⟩ := by
  rw [readAt,List.getElem?_eq_getElem (by simpa),Option.getD_some,List.getElem_ofFn]

theorem collision_iff {n : ℕ} (u v w : Axis n) : collision (encode u v w) ↔ hit u v w := by
  simp only [collision,encode,pairFst_pair,pairSnd_pair,List.length_ofFn,hit,Bool.and_eq_true]
  constructor
  · rintro ⟨i,h,p⟩
    rw [access u i h,access v i h,access w i h] at p
    exact ⟨⟨i,h⟩,p⟩
  · rintro ⟨⟨i,h⟩,p⟩
    refine ⟨i,h,?_⟩
    rw [access u i h,access v i h,access w i h]
    exact p

def easy : Language := {z | ¬ collision z}
theorem easy_P : easy ∈ P := FPPred.mem_P collision_fp.not

theorem represents {n : ℕ} (u v w : Axis n) :
    T False u v w = if encode u v w ∈ easy then 1 else 0 := by
  simp only [T,gap_eq,easy,Set.mem_ofPred_eq,collision_iff]
  by_cases h : hit u v w <;> simp [h]

/-- This quantifies over ONE language before any scale or polynomial.
Even allowing arbitrary nonuniform decompositions does not help. -/
theorem ordinary_counterexample :
    ∃ D ∈ P, (∀ n (u v w : Axis n),
        T False u v w = if encode u v w ∈ D then 1 else 0) ∧
      ∀ c d bound : ℕ, ∃ n > bound,
        ∀ k, attainable False n (4*n) k → (4*n)*(c*(n+1)^d) < k := by
  refine ⟨easy,easy_P,fun _ => represents,fun c d bound => ?_⟩
  obtain ⟨n,hn,lt⟩ := BarrierRoundTrip.Joint.gap c d bound
  have pos : 0 < n := by omega
  refine ⟨n,hn,fun k ok => ?_⟩
  have lo := (exact_price False pos le_rfl).2 (show k ∈ {j | attainable False n (4*n) j} from ok)
  rw [ite_eq_right (by simp : ¬False)] at lo
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left lt (by omega)) lo

/-- For any source language, the combined tensor evaluator has precisely
the source's deterministic tractability. Even the empty source has the
full weighted lower bound, at every size. -/
def evaluate (S : Language) : Language :=
  {z | pairFst z ∉ S ∧ ¬collision (pairSnd z)}

theorem control (S : Language) : evaluate S ∈ P ↔ S ∈ P := by
  constructor
  · intro h
    have quick : FPPred (fun z => z ∈ evaluate S) := exists_decisionFn_of_mem_P h
    have fixed := mem_FP_pair id_mem_FP (constFn_mem_FP (pair [] (pair [] [])))
    apply FPPred.mem_P
    apply (quick.comp fixed).not.of_iff
    intro x
    simp [evaluate,collision]
  · intro h
    have quick : FPPred (fun z => z ∈ S) := exists_decisionFn_of_mem_P h
    exact FPPred.mem_P ((quick.comp pairFst_mem_FP).not.and (collision_fp.comp pairSnd_mem_FP).not)

theorem evaluation (S : Language) (x : W) {n : ℕ} (u v w : Axis n) :
    T (x ∈ S) u v w = if pair x (encode u v w) ∈ evaluate S then 1 else 0 := by
  simp only [T,gap_eq,evaluate,Set.mem_ofPred_eq,pairFst_pair,pairSnd_pair,collision_iff]
  by_cases a : x ∈ S <;> by_cases b : hit u v w <;> simp [a,b]

/-- A public, predetermined zero address. No input-dependent location
of the lexicographic maximum is supplied. -/
theorem kernel_link {x y : W} (b : Positive.compiled x y) {n : ℕ} (u v w : Axis n) :
    T (x ∈ SAT3) u v w =
      (if Positive.parity y (repeated x false) true = true then 1 else 0) * T False u v w := by
  have p := Thread.allowed.mpr (Thread.fallback x).1
  have f := ((Positive.boundary b p).1).trans (Boundary.sample x).2.1
  simp only [T,gap_eq,f]
  by_cases a : x ∈ SAT3 <;> simp [a]

def discountLang (n q : ℕ) : Language :=
  {x | ∃ k < q*2^n, attainable (x ∈ SAT3) n q k}

theorem discount_iff {n q : ℕ} (hn : 0 < n) (hq : 4*n ≤ q) :
    discountLang n q = SAT3 := by
  ext x
  have h := exact_price (x ∈ SAT3) hn hq
  constructor
  · rintro ⟨k,cheap,ok⟩
    by_contra miss
    rw [ite_eq_right miss] at h
    exact (Nat.not_lt_of_ge (h.2 ok)) cheap
  · intro sat
    rw [ite_eq_left sat] at h
    have pos : 0 < q := by omega
    exact ⟨0,by positivity,h.1⟩

theorem cost_language {n q : ℕ} (hn : 0 < n) (hq : 4*n ≤ q) :
    NPComplete (discountLang n q) ∧
    (discountLang n q ∈ P ↔ P = NP) ∧
    (evaluate SAT3 ∈ P ↔ P = NP) := by
  have sat : NPComplete SAT3 :=
    ⟨SAT.ThreeSAT.language_mem_NP,SAT.ThreeSAT.NPHard_language⟩
  have eq : SAT3 ∈ P ↔ P = NP :=
    ⟨fun h => sat.2.P_eq_NP_of_mem_P h,fun h => h.symm ▸ sat.1⟩
  rw [discount_iff hn hq,control]
  exact ⟨sat,eq,eq⟩

end
end DefectTensor
