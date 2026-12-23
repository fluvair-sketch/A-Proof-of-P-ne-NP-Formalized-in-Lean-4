import FenceRead

/-! Separate the equality decider from the generator of each
directed clause. All computations here are ordinary polynomial
time on unrestricted current inputs. -/
namespace KnotRoundTrip.Next.Fence
open Flags (Graph)
open Chambers.Geo (Space cube)
open Complexity BarrierRoundTrip
open Stars (W)
open Finset
open unitInterval
open scoped Classical ContinuousMap
noncomputable section
variable {m i j k : ℕ} {u v : Data} {G : Graph}

open Residue (decode public_fp)
variable {Z : W → W} {J K : W → ℕ}
theorem count_fp : UnaryFn width :=
  (((UnaryFn.length public_fp).sub (UnaryFn.const 3)).div (UnaryFn.const 3)).add (UnaryFn.const 1)
theorem extent_fp : UnaryFn (fun z => (source z).size) :=
  ((UnaryFn.const 4).mul count_fp).add (UnaryFn.const 1)
theorem left_fp (t : Z∈FP) (s : UnaryFn J) :
    FPPred (fun z => left (Z z) (J z)=true) :=
  FPPred.getBit (mem_FP_comp t public_fp) s
theorem right_fp (t : Z∈FP) (s : UnaryFn J) :
    FPPred (fun z => right (Z z) (J z)=true) :=
  FPPred.getBit (mem_FP_comp t public_fp)
    (((UnaryFn.const 2).mul (count_fp.comp t)).add s)

theorem bool_eq {a b : W → Bool} (u : FPPred (fun z => a z=true))
    (v : FPPred (fun z => b z=true)) : FPPred (fun z => a z=b z) :=
  ((u.and v).or (u.not.and v.not)).of_iff fun z => by cases a z <;> cases b z <;> decide

theorem fast : problem∈P := by
  have p := bool_eq (left_fp pairFst_mem_FP UnaryFn.index)
    (right_fp pairFst_mem_FP UnaryFn.index)
  apply FPPred.mem_P
  refine (Flags.test_fp.and (FPPred.forall_lt count_fp p)).of_iff fun z => ?_
  simp only [answer,pairFst_pair,pairSnd_pair,List.length_replicate,equality,same]

theorem group_fp (j : UnaryFn J) : UnaryFn (fun z => group (J z)) :=
  (j.sub (UnaryFn.const 1)).div (UnaryFn.const 4)
theorem slot_fp (j : UnaryFn J) : UnaryFn (fun z => slot (J z)) :=
  (j.sub (UnaryFn.const 1)).mod (UnaryFn.const 4)
theorem tip_fp (j : UnaryFn J) : FPPred (fun z => tip (J z)) :=
  (FPPred.eq j (UnaryFn.const 0)).not.and (FPPred.lt (slot_fp j) (UnaryFn.const 2))
theorem colour_fp (j : UnaryFn J) : FPPred (fun z => colour (J z)=true) :=
  (FPPred.eq (slot_fp j) (UnaryFn.const 1)).of_iff (fun _ => decide_eq_true_iff.symm)
theorem far_fp (j : UnaryFn J) (k : UnaryFn K) : FPPred (fun z => remote (J z) (K z)) :=
  (FPPred.eq j (UnaryFn.const 0)).not.and ((FPPred.eq k (UnaryFn.const 0)).not.and
    (FPPred.eq (group_fp j) (group_fp k)).not)

theorem branch {a b c : W → Prop} [DecidablePred a] (p : FPPred a) (u : FPPred b) (v : FPPred c) :
    FPPred (fun z => if a z then b z else c z) :=
  ((p.and u).or (p.not.and v)).of_iff fun z => by
    by_cases t : a z <;> simp [t]

theorem edge_fp (p : Z∈FP) (j : UnaryFn J) (k : UnaryFn K) :
    FPPred (fun z => (source (Z z)).exclude (J z) (K z)=true) := by
  have a := (FPPred.eq j k).or ((far_fp j k).or ((tip_fp j).and (tip_fp k)))
  have l := bool_eq (left_fp p (group_fp j)) (colour_fp j)
  have r := bool_eq (right_fp p (group_fp k)) (colour_fp k)
  have f := branch a (FPPred.const False)
    (branch (tip_fp j) l.not (branch (tip_fp k) r (FPPred.const True)))
  refine f.of_iff fun z => ?_
  simp only [source,graph,bar]
  split_ifs <;> simp_all

end
end KnotRoundTrip.Next.Fence
