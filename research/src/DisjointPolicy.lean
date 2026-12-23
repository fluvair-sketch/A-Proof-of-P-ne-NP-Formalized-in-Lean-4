import DisjointCount

/-! A fixed polynomial-time program also attains the minimum
number of large edges. The two optimizations need not select
the same program. -/
namespace KnotRoundTrip.Next.Shore.Apex.Single.Sensitivity.Paths
open Complexity Complexity.SAT BarrierRoundTrip
open scoped Classical
noncomputable section
variable {i j n k t : ℕ} {r h b d : Bool} {u v a : TotalAssignment} {ρ : ℕ → Bool}
  {R : Bits → Bits} {x y z : Bits}

open Fibre (Slot peak ok)
variable {a₀ a₁ : Data} {W Z : Table} {f : TotalAssignment → Bool}

open Finset
variable {K L D : Bits → ℕ} {Y : Bits → Bits}
theorem zero_fp (p : Y∈FP) (g : UnaryFn K) (v : UnaryFn D) :
    FPPred (fun x => Sensitivity.fill (K x) false (Assignment.get (Y x))
      (D x)=true) := by
  have membership : FPPred (fun x => D x∈dataSet (K x)) :=
    in_image (V:=X) at_data g (((UnaryFn.const 2).mul g).add (UnaryFn.const 1)) v
  have c := (UnaryFn.const 6).mul g
  have f : FPPred (fun x => D x∈firstSet (K x)) := in_image (V:=F) at_first g c v
  have t : FPPred (fun x => D x∈lastSet (K x)) := in_image (V:=G) at_last g c v
  have o : FPPred (fun x => D x∈evenSet (K x)) :=
    in_image (V:=fun n j => F n (2*j)) (fun k l => at_first k ((UnaryFn.const 2).mul l))
      g ((UnaryFn.const 3).mul g) v
  have y : FPPred (fun _ : Bits => true=true) := FPPred.const _
  have n : FPPred (fun _ : Bits => false=true) := FPPred.const _
  have e : FPPred (fun x => D x=B (K x)) :=
    FPPred.eq v ((UnaryFn.const 6).add (shape g))
  exact branch (FPPred.eq v (shape g)) n (branch e y (branch membership n
    (branch f (branch o y n) (branch t n (Sensitivity.read p v)))))

theorem basic_fp (p : Y∈FP) (g : UnaryFn K) (v : UnaryFn D) :
    FPPred (fun x => basic (K x) (Assignment.get (Y x)) (D x)=true) := by
  have n : FPPred (fun _ : Bits => false=true) := FPPred.const _
  have y : FPPred (fun x =>
      set (page (K x)) false (Assignment.get (Y x)) (D x)=true) := by
    refine (branch (FPPred.eq v (shape g)) n (Sensitivity.read p v)).of_iff fun z => ?_
    split
    · next h =>
      rw [h]
      rw [N,at_mode]
    next h => rw [away h]
  have u : FPPred (fun x => Assignment.get (Y x) (B (K x))=true) :=
    Sensitivity.read p ((UnaryFn.const 6).add (shape g))
  refine (branch u y (zero_fp p g v)).of_iff fun x => ?_
  unfold basic
  split <;> rfl


def minimizer (x : Bits) := Assignment.ofFn (size (pairFst x))
  (basic (index (pairFst x)) (Assignment.get (pairSnd x)))

theorem efficient : minimizer∈FP := by
  have c := basic_fp (mem_FP_comp pairFst_mem_FP pairSnd_mem_FP)
    (index_fp.comp (mem_FP_comp pairFst_mem_FP pairFst_mem_FP)) UnaryFn.index
  have l : UnaryFn (fun x => size (pairFst x)) :=
    (UnaryFn.length (mem_FP_comp pairFst_mem_FP Single.fast)).add (UnaryFn.const 1)
  unfold minimizer Assignment.ofFn
  apply bitwise_mem_FP l.mem_FP c.flag_mem_FP
  intro z i
  simp only [Function.comp_apply,pairFst_pair,pairSnd_pair,List.length_replicate]
  cases basic (index (pairFst z)) (Assignment.get (pairSnd z)) i <;> rfl

theorem runs (n : ℕ) : (fun y => minimizer (pair (page n) y))=simple n := by
  funext x
  rw [minimizer,pairFst_pair,pairSnd_pair,found]
  rfl


theorem optimum :
    ∃ P∈FP, ∀ n>0,
      let R := answer P n
      restorer n R ∧ Nonempty (graph n R ≃ Pattern n) ∧
      (∀ T, restorer n T → Nonempty (Pattern n ↪ graph n T)) ∧
      Fintype.card (Pattern n)=2^(3*n) := by
  refine ⟨minimizer,efficient,fun n e => ?_⟩
  have t := minimum e
  rw [show answer minimizer n=simple n from runs n]
  exact ⟨t.2.2.1,t.2.2.2,t.2.1,t.1⟩

end
end KnotRoundTrip.Next.Shore.Apex.Single.Sensitivity.Paths
