import PoolFP

/-! A fine enough joint observation fixes every slot's native prefix
observation and the equality pattern of the entire candidate vector. -/
namespace SecondExchange
open Complexity LivePairs FixedTests PNP.TriangleSimulation
open scoped Classical
noncomputable section

private theorem slot_reader {m : ℕ} (i : Slot m) :
    ∃ f ∈ FP, ∀ x (a : Board m), f (wire x a) = a i := by
  cases i with
  | none =>
    exact ⟨fun w => pairFst (pairSnd w), mem_FP_comp pairSnd_mem_FP pairFst_mem_FP,
      fun x a => by simp only [wire, pairSnd_pair, pairFst_pair]⟩
  | some i =>
    obtain ⟨f, hf, read⟩ := read_code_fp i
    exact ⟨fun w => f (pairSnd (pairSnd w)),
      mem_FP_comp (mem_FP_comp pairSnd_mem_FP pairSnd_mem_FP) hf,
      fun x a => by simp only [wire, pairSnd_pair, read]⟩

private theorem equality_level {f g : List Bool → List Bool} (hf : f ∈ FP) (hg : g ∈ FP) :
    ∃ k, ∀ x y, signature k x = signature k y → (f x = g x ↔ f y = g y) := by
  have short : ∀ x, (Cobham.eqFlag (f x) (g x)).length ≤ 1 := by
    intro x
    rcases Cobham.eqFlag_flag (f x) (g x) with h | h <;> simp [h]
  have eq : FPPred (fun x => f x = g x) :=
    (FPPred.of_bounded_key (eqFlagFn_mem_FP hf hg) short (fun s => s = [true])).of_iff
      fun x => Cobham.eqFlag_eq_true_iff _ _
  obtain ⟨k, cap⟩ := (test_iff _).mp (FPPred.mem_P eq)
  exact ⟨k, fun x y e => decide_eq_decide.mp (cap.constant_on_types (u:=x) (v:=y) e)⟩

theorem slot_level (m k : ℕ) : ∃ l ≥ k, ∀ (q : LivePairs.Query) (a b : Board m),
    obs l (FixedTests.packed q) a = obs l (FixedTests.packed q) b →
    (∀ i, LivePairs.view k (q.1,a i) = LivePairs.view k (q.1,b i)) ∧
    (∀ i j, (a i = a j ↔ b i = b j)) := by
  choose get hp extract using fun i : Slot m => slot_reader i
  have root : (fun z => pairFst (pairFst z)) ∈ FP :=
    mem_FP_comp pairFst_mem_FP pairFst_mem_FP
  choose n read using fun i => modulus (mem_FP_pair root (hp i)) k
  choose t sameAt using fun i j => equality_level (hp i) (hp j)
  let ns := Finset.univ.sup n
  let ts := Finset.univ.sup (fun i => Finset.univ.sup (t i))
  let l := max k (max ns ts)
  refine ⟨l, le_max_left _ _, fun q a b e => ?_⟩
  have drop (r : ℕ) (le : r ≤ l) : obs r (packed q) a = obs r (packed q) b := by
    obtain ⟨π, proj⟩ := signature_refines le
    exact (proj _).symm.trans ((congrArg π e).trans (proj _))
  constructor
  · intro i
    have le : n i ≤ ns := Finset.le_sup (f:=n) (Finset.mem_univ i)
    have h := read i (wire (packed q) a) (wire (packed q) b) (drop (n i)
      (le.trans ((le_max_left _ _).trans (le_max_right _ _))))
    rw [extract, extract] at h
    simp only [wire, packed, pairFst_pair] at h
    exact h
  · intro i j
    have le : t i j ≤ ts := (Finset.le_sup (f:=t i) (Finset.mem_univ j)).trans
      (Finset.le_sup (f:=fun i => Finset.univ.sup (t i)) (Finset.mem_univ i))
    have h := sameAt i j (wire (packed q) a) (wire (packed q) b) (drop (t i j)
      (le.trans ((le_max_right _ _).trans (le_max_right _ _))))
    simpa only [extract] using h

end
end SecondExchange

#print axioms SecondExchange.slot_level
