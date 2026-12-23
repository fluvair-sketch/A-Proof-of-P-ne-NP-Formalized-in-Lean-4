import ExtensionBound

/-!
# Adaptive deterministic queries to K15-tagged singleton inputs

One node returns an entire field element. The choice of field and of
point at the next node may both depend on that answer. We count queries,
not computation steps, and we do not limit nonuniform local computation.
-/
namespace BarrierRoundTrip.ExtensionBound
open MvPolynomial Finset
open scoped Classical
noncomputable section
variable {ι : Type*} {K : ι → Type} {σ : Type}

inductive Tree {ι : Type*} (K : ι → Type) (σ : Type) where
  | leaf (answer : Bool)
  | ask (i : ι) (x : σ → K i) (next : K i → Tree K σ)

namespace Tree
variable [∀ i, Field (K i)] [∀ i, Fintype (K i)]

def run (R : Tree K σ) (P : ∀ i, MvPolynomial σ (K i)) : Bool :=
  match R with
  | .leaf b => b
  | .ask i x next => run (next (eval x (P i))) P

def allZero : Tree K σ → Bool
  | .leaf b => b
  | .ask _ _ next => allZero (next 0)

def count : Tree K σ → ℕ
  | .leaf _ => 0
  | .ask _ _ next => count (next 0) + 1

def record : Tree K σ → Finset (Probe K σ)
  | .leaf _ => ∅
  | .ask i x next => insert ⟨i,x⟩ (record (next 0))

def depth : Tree K σ → ℕ
  | .leaf _ => 0
  | .ask _ _ next => univ.sup (fun a => depth (next a)) + 1

omit [∀ i, Fintype (K i)] in
theorem match_zero (R : Tree K σ) (P : ∀ i, MvPolynomial σ (K i))
    (h : ∀ x ∈ R.record, eval x.2 (P x.1) = 0) : R.run P = R.allZero := by
  induction R with
  | leaf => rfl
  | ask i x next ih =>
    have a : eval x (P i) = 0 := h ⟨i,x⟩ (mem_insert_self _ _)
    rw [run, a, allZero]
    exact ih 0 fun y m => h y (mem_insert_of_mem m)

omit [∀ i, Fintype (K i)] in
theorem card_le_count (R : Tree K σ) : R.record.card ≤ R.count := by
  induction R with
  | leaf => exact le_rfl
  | ask i x next ih => exact (card_insert_le _ _).trans (Nat.succ_le_succ (ih 0))

theorem count_le_depth (R : Tree K σ) : R.count ≤ R.depth := by
  induction R with
  | leaf => exact le_rfl
  | ask i x next ih =>
    rw [count, depth]
    exact Nat.succ_le_succ ((ih 0).trans (Finset.le_sup (f:=fun a => (next a).depth) (mem_univ 0)))

theorem card_le_depth (R : Tree K σ) : R.record.card ≤ R.depth :=
  R.card_le_count.trans R.count_le_depth

variable {n : ℕ}
def solves (R : Tree K (Axis n)) : Prop :=
  ∀ (a : Axis n → Bool) (P : ∀ i, MvPolynomial (Axis n) (K i)),
    (∀ i, Spike a (P i)) → R.run P = tag (slot a)

/-- No correctness assumption is made about the all-zero input, which is
outside the promise. A transcript on that input is extended to an actual
promised instance with the opposite label. -/
theorem adversary (R : Tree K (Axis n)) (small : R.record.card < 3 * 2^n) :
    ∃ (a : Axis n → Bool) (P : ∀ i, MvPolynomial (Axis n) (K i)),
      (∀ i, Spike a (P i)) ∧ R.run P ≠ tag (slot a) := by
  obtain ⟨a,P,ans,ok,quiet⟩ := hidden_tag R.record small (!R.allZero)
  refine ⟨a,P,ok,?_⟩
  rw [R.match_zero P quiet,ans]
  cases R.allZero <;> decide

theorem lower (R : Tree K (Axis n)) (ok : R.solves) : 3 * 2^n ≤ R.depth := by
  by_contra! short
  obtain ⟨a,P,valid,bad⟩ := R.adversary (lt_of_le_of_lt R.card_le_depth short)
  exact bad (ok a P valid)

/-- Matching upper bound: only sample the Boolean addresses in the
three slots bearing the positive tag. -/
private def search (i : ι) : List (σ → Bool) → Tree K σ
  | [] => .leaf false
  | a::tail => .ask i (vertex a) fun z => if z = 1 then .leaf true else search i tail

private theorem search_bound (i : ι) (L : List (σ → Bool)) :
    (search (K:=K) i L).depth ≤ L.length := by
  induction L with
  | nil => exact le_rfl
  | cons a L ih =>
    rw [search,depth,List.length_cons]
    apply Nat.succ_le_succ
    apply Finset.sup_le
    intro v _
    split
    · exact Nat.zero_le _
    · exact ih

omit [∀ i, Fintype (K i)] in
private theorem search_correct [Fintype σ] (i : ι) (L : List (σ → Bool))
    (a : σ → Bool) (P : ∀ j, MvPolynomial σ (K j)) (ok : Spike a (P i)) :
    (search i L).run P = true ↔ a ∈ L := by
  induction L with
  | nil => simp [search,run]
  | cons b L ih =>
    by_cases e : b = a
    · subst b
      simp [search,run,ok.2]
    · simp [search,run,ok.2,e,Ne.symm e,ih]

private def positives (n : ℕ) := (univ : Finset (Axis n → Bool)).filter (fun a => tag (slot a) = true)

private def split (n : ℕ) :
    {a : Axis n → Bool // tag (slot a) = true} ≃
      {v : Bool × Bool × Bool // tag v = true} × (Fin n → Bool) where
  toFun a := (⟨slot a.val,a.property⟩,fun j => a.val (some (some (some j))))
  invFun p := ⟨fun
    | none => p.1.val.1
    | some none => p.1.val.2.1
    | some (some none) => p.1.val.2.2
    | some (some (some j)) => p.2 j, p.1.property⟩
  left_inv a := by
    apply Subtype.ext
    funext i
    rcases i with _|(_|(_|j)) <;> rfl
  right_inv p := rfl

private theorem positive_count (n : ℕ) : (positives n).card = 3 * 2^n := by
  have three : Fintype.card {v : Bool × Bool × Bool // tag v = true} = 3 := by decide
  have h := Fintype.card_congr (split n)
  rw [Fintype.card_prod,three,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,
    Fintype.card_subtype] at h
  exact h

theorem optimal (n : ℕ) (i : ι) :
    ∃ R : Tree K (Axis n), R.solves ∧ R.depth = 3 * 2^n := by
  let R : Tree K (Axis n) := search i (positives n).toList
  have ok : R.solves := by
    intro a P h
    apply Bool.eq_iff_iff.mpr
    rw [show R=search i (positives n).toList from rfl,search_correct (K:=K) i _ a P (h i)]
    simp [positives]
  have le : R.depth ≤ 3 * 2^n :=
    (search_bound (K:=K) i (positives n).toList).trans_eq (by rw [length_toList,positive_count])
  exact ⟨R,ok,le.antisymm (R.lower ok)⟩

end Tree
end
end BarrierRoundTrip.ExtensionBound

#print axioms BarrierRoundTrip.ExtensionBound.Tree.match_zero
#print axioms BarrierRoundTrip.ExtensionBound.Tree.adversary
#print axioms BarrierRoundTrip.ExtensionBound.Tree.lower
#print axioms BarrierRoundTrip.ExtensionBound.Tree.optimal
