import PoolData

/-!
For fixed width and observation level, each survivor is produced by one FP
function of the initial packed input. Neither a live-prefix oracle nor a
variable-size policy table is supplied to the function.
-/
namespace SecondExchange
open Complexity
open scoped Classical
noncomputable section

variable {m : ℕ}

theorem read_code_fp (i : Fin m) :
    ∃ f ∈ FP, ∀ p : Pool m, f (code m p) = p i := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · exact ⟨pairFst, pairFst_mem_FP, fun p => pairFst_pair _ _⟩
    · obtain ⟨f, hf, read⟩ := ih j
      refine ⟨fun x => f (pairSnd x), mem_FP_comp pairSnd_mem_FP hf, fun p => ?_⟩
      simp only [code, pairSnd_pair, read]

theorem code_fp (p : List Bool → Pool m)
    (hp : ∀ i, (fun x => p x i) ∈ FP) : (fun x => code m (p x)) ∈ FP := by
  induction m with
  | zero => exact constFn_mem_FP []
  | succ m ih =>
    exact mem_FP_pair (hp 0) (ih (fun x i => p x i.succ) (fun i => hp i.succ))

private theorem sweep_fp (k : ℕ) (d : Policy m) (root : List Bool → List Bool)
    (p : List Bool → Pool m) (hr : root ∈ FP) (hp : ∀ i, (fun x => p x i) ∈ FP)
    (js : List (Fin m)) (i : Fin m) :
    (fun x => sweep k d (root x) (p x) js i) ∈ FP := by
  induction js generalizing i with
  | nil => exact Cobham.appendFn_mem_FP (hp i) (constFn_mem_FP [false])
  | cons j js ih =>
    have extra := Cobham.appendFn_mem_FP (hp j) (constFn_mem_FP [true])
    have tail := code_fp (fun x => sweep k d (root x) (p x) js) ih
    have board := mem_FP_pair hr (mem_FP_pair extra tail)
    have flag := (FixedTests.read k (fun s => d s = some i)).comp board
    exact flag.ite_mem_FP extra (ih i)

private theorem machine (k : ℕ) (d : Policy m) :
    ∃ F ∈ FP, ∀ x (p : Pool m), F (pair x (code m p)) = pair x (code m (layer k d x p)) := by
  choose get get_fp read using (fun i : Fin m => read_code_fp i)
  let load : List Bool → Pool m := fun z i => get i (pairSnd z)
  have reads (i : Fin m) : (fun z => load z i) ∈ FP := mem_FP_comp pairSnd_mem_FP (get_fp i)
  have step := code_fp (fun z => layer k d (pairFst z) (load z))
    (sweep_fp k d pairFst load pairFst_mem_FP reads (List.finRange m))
  refine ⟨fun z => pair (pairFst z) (code m (layer k d (pairFst z) (load z))),
    mem_FP_pair pairFst_mem_FP step, fun x p => ?_⟩
  have back : load (pair x (code m p)) = p := by
    funext i
    unfold load
    rw [pairSnd_pair, read]
  simp only [pairFst_pair, back]

private theorem code_size (p : Pool m) (n : ℕ) (eq : ∀ i, (p i).length = n) :
    (code m p).length = 2 * m * (n+1) := by
  induction m with
  | zero => simp [code]
  | succ m ih =>
    rw [code, pair_length, eq, ih _ (fun i => eq i.succ)]
    ring

private theorem growth (k : ℕ) (d : Policy m) (x : List Bool) (p : Pool m)
    (n : ℕ) (eq : ∀ i, (p i).length = n) (js : List (Fin m)) (i : Fin m) :
    (sweep k d x p js i).length = n + 1 := by
  induction js with
  | nil => simp [sweep, eq]
  | cons j js ih =>
    rw [sweep, trim]
    split
    · simp [eq]
    · exact ih

/-- Every record keeps the literal root and a vector of equal-length
prefixes. A whole layer adds exactly two bits per retained slot. -/
private theorem orbit_size (k : ℕ) (d : Policy m) (x : List Bool) (n : ℕ) :
    (pair x (code m ((layer k d x)^[n] (initialPool m x)))).length =
      2*x.length + 2 + 2*m*((pairSnd x).length + n + 1) := by
  have lengths (j : ℕ) : ∀ i, ((layer k d x)^[j] (initialPool m x) i).length =
      (pairSnd x).length + j := by
    induction j with
    | zero => intro i; rfl
    | succ j ih =>
      intro i
      rw [Function.iterate_succ_apply']
      exact growth k d x _ _ ih (List.finRange m) i
  rw [pair_length, code_size _ _ (lengths n)]

theorem result_fp (k : ℕ) (d : Policy m) (i : Fin m) :
    (fun x => result k d x i) ∈ Complexity.FP := by
  obtain ⟨F, hF, step⟩ := machine k d
  let init := fun x => pair x (code m (initialPool m x))
  have hi : init ∈ FP :=
    mem_FP_pair id_mem_FP (code_fp (initialPool m) (fun _ => pairSnd_mem_FP))
  have clock : UnaryFn depth :=
    ((UnaryFn.length pairFst_mem_FP).add (UnaryFn.const 1)).sub (UnaryFn.length pairSnd_mem_FP)
  have run (x : List Bool) (n : ℕ) : F^[n] (init x) =
      pair x (code m ((layer k d x)^[n] (initialPool m x))) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, step, Function.iterate_succ_apply']
  have loop := iterate_mem_FP_of_step_le hF hi clock.mem_FP (2*m) (by
    intro x n _
    rw [run, run, orbit_size, orbit_size]
    exact le_of_eq (by ring))
  obtain ⟨read, hr, ok⟩ := read_code_fp i
  refine mem_FP_of_eq (mem_FP_comp (mem_FP_comp loop pairSnd_mem_FP) hr) fun x => ?_
  change read (pairSnd (F^[(List.replicate (depth x) true).length] (init x))) = _
  rw [List.length_replicate, run, pairSnd_pair, ok]
  rfl

end
end SecondExchange

#print axioms SecondExchange.read_code_fp
#print axioms SecondExchange.code_fp
#print axioms SecondExchange.result_fp
