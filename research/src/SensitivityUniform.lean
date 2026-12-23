import SensitivityIndex

/-! One program attains the minimum on every member of the
family. Its inputs are the visible P plate and the new upper
ticket. It performs no search through old NP instances. -/
namespace KnotRoundTrip.Next.Shore.Apex.Single.Sensitivity
open Complexity Complexity.SAT BarrierRoundTrip
open TapeCuts (skip)
open Overall.Cap (stamp)
open Fibre (Slot peak ok)
open scoped Classical
noncomputable section
variable {s t b d : Bool} {a u v : TotalAssignment} {z w x y : Bits} {i j n m k r : ℕ}
  {φ ψ : CNF} {R : Bits → Bits}

open Finset
variable {S T : Finset ℕ}

variable {K L D : Bits → ℕ} {Z : Bits → Bits}

variable {E J : Bits → Bool}
theorem branch {p : Bits → Prop} [DecidablePred p]
    (t : FPPred p) (a : FPPred (fun x => E x=true)) (b : FPPred (fun x => J x=true)) :
    FPPred (fun x => (if p x then E x else J x)=true) := by
  refine (Fence.branch t a b).of_iff fun x => ?_
  split <;> rfl

theorem read (p : Z∈FP) (g : UnaryFn K) :
    FPPred (fun x => Assignment.get (Z x) (K x)=true) := FPPred.getBit p g
theorem fill_fp (p : Z∈FP) (g : UnaryFn K) (v : UnaryFn D) :
    FPPred (fun x => fill (K x) (value (K x) (Assignment.get (Z x))) (Assignment.get (Z x))
      (D x)=true) := by
  have membership : FPPred (fun x => D x∈dataSet (K x)) :=
    in_image (V:=X) at_data g (((UnaryFn.const 2).mul g).add (UnaryFn.const 1)) v
  have c := (UnaryFn.const 6).mul g
  have f : FPPred (fun x => D x∈firstSet (K x)) := in_image (V:=F) at_first g c v
  have t : FPPred (fun x => D x∈lastSet (K x)) := in_image (V:=G) at_last g c v
  have o : FPPred (fun x => D x∈evenSet (K x)) :=
    in_image (V:=fun n j => F n (2*j)) (fun k l => at_first k ((UnaryFn.const 2).mul l))
      g ((UnaryFn.const 3).mul g) v
  let bit := fun x => value (K x) (Assignment.get (Z x))
  have u : FPPred (fun x => bit x=true) := read p (at_data g (UnaryFn.const 0))
  have h : FPPred (fun x => (!bit x)=true) := u.not.of_iff fun _ => by simp
  have y : FPPred (fun _ : Bits => true=true) := FPPred.const _
  have n : FPPred (fun _ : Bits => false=true) := FPPred.const _
  have e : FPPred (fun x => D x=B (K x)) :=
    FPPred.eq v ((UnaryFn.const 6).add (shape g))
  exact branch (FPPred.eq v (shape g)) n (branch e y (branch membership u
    (branch f (branch o h u) (branch t n (read p v)))))

theorem project_fp (p : Z∈FP) (g : UnaryFn K) (v : UnaryFn D) :
    FPPred (fun x => project (K x) (Assignment.get (Z x)) (D x)=true) := by
  have n : FPPred (fun _ : Bits => false=true) := FPPred.const _
  have y : FPPred (fun x =>
      set (page (K x)) false (Assignment.get (Z x)) (D x)=true) := by
    refine (branch (FPPred.eq v (shape g)) n (read p v)).of_iff fun z => ?_
    split
    · next h =>
      rw [h]
      rw [N,at_mode]
    next h => rw [away h]
  have u : FPPred (fun x => Assignment.get (Z x) (B (K x))=true) :=
    read p ((UnaryFn.const 6).add (shape g))
  refine (branch u y (fill_fp p g v)).of_iff fun x => ?_
  unfold project
  split <;> rfl

def program (x : Bits) := Assignment.ofFn (size (pairFst x))
  (project (index (pairFst x)) (Assignment.get (pairSnd x)))

theorem fast : program∈FP := by
  have c := project_fp (mem_FP_comp pairFst_mem_FP pairSnd_mem_FP)
    (index_fp.comp (mem_FP_comp pairFst_mem_FP pairFst_mem_FP)) UnaryFn.index
  have l : UnaryFn (fun x => size (pairFst x)) :=
    (UnaryFn.length (mem_FP_comp pairFst_mem_FP Single.fast)).add (UnaryFn.const 1)
  unfold program Assignment.ofFn
  apply bitwise_mem_FP l.mem_FP c.flag_mem_FP
  intro z i
  simp only [Function.comp_apply,pairFst_pair,pairSnd_pair,List.length_replicate]
  cases project (index (pairFst z)) (Assignment.get (pairSnd z)) i <;> rfl

theorem hits (n : ℕ) : (fun y => program (pair (page n) y))=action n := by
  funext x
  rw [program,pairFst_pair,pairSnd_pair,found]
  rfl

end
end KnotRoundTrip.Next.Shore.Apex.Single.Sensitivity
