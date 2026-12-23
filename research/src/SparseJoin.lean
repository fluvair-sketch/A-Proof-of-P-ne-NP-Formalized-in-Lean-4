import StackExtension
import SparseUpper
import SparseLower

/-! Nonuniform simplicity and deterministic query complexity are
compatible on the very same family. Restrict attention to truth tables
that are the disjunction of at most eight point tests. -/
namespace BarrierRoundTrip.Stack
open ProjectedDensity
open Weave.OddCube (Filling Corner)
open scoped Classical
noncomputable section
set_option synthInstance.maxSize 2048
variable {m n : ℕ}

def few (t : Address m n → Bool) := Sparse.small t

theorem few_iff {t : Address m n → Bool} :
    few t ↔ ∃ S : Finset (Address m n), S.card ≤ 8 ∧ ∀ x, t x = true ↔ x ∈ S := by
  have width : Fintype.card Corner = 8 := by decide
  change (Sparse.marks t).card ≤ Fintype.card Corner ↔ _
  rw [width]
  constructor
  · exact fun h => ⟨_,h,fun _ => by simp [Sparse.marks]⟩
  · rintro ⟨S,le,e⟩
    have same : Sparse.marks t = S := by ext x; simp [Sparse.marks,e]
    rwa [same]

theorem small_test {f : Filling} (hf : Weave.OddCube.Odd f)
    (t : Address m n → Bool) (s : few t) : accepts f (expand t) ↔ Sparse.wins t := by
  constructor
  · rintro ⟨a,ok⟩
    refine ⟨a, fun j => ?_⟩
    have odd := (LocalNatural.accept_iff hf _).mp ok j
    by_contra! no
    have zero : (fun i => project (expand t a) i j) = fun _ => false := by
      funext i
      apply decide_eq_false
      rintro ⟨w,hit⟩
      exact no (i,w) hit
    rw [zero] at odd
    exact Bool.false_ne_true odd
  · intro hit
    obtain ⟨a,z,e⟩ := Sparse.unique_row s hit
    refine ⟨a,(LocalNatural.accept_iff hf _).mpr (fun j => ?_)⟩
    have col : (fun i => project (expand t a) i j) = fun i => decide (i=(z j).1) := by
      funext i
      apply decide_eq_decide.mpr
      constructor
      · rintro ⟨w,h⟩
        exact congrArg Prod.fst ((e a j (i,w)).mp h).2
      · intro h
        exact ⟨(z j).2,(e _ _ _).mpr ⟨rfl,Prod.ext h rfl⟩⟩
    rw [col]
    generalize (z j).1 = c
    rcases c with ⟨a,b,c⟩
    cases a <;> cases b <;> cases c <;> rfl

def sparseCost (m n : ℕ) := (2^m + 7) * (8 * 2^n)

theorem fixed_cost (m n : ℕ) :
    Sparse.cost (Witness m) Corner (Corner × Witness n) = sparseCost m n := by
  have width : Fintype.card Corner = 8 := by decide
  simp only [Sparse.cost,sparseCost,Witness,Fintype.card_prod,Fintype.card_fun,
    Fintype.card_bool,Fintype.card_fin,width]
  have pos : 0 < (2:ℕ)^m := Nat.pow_pos (by decide)
  rw [show 2^m - 1 + 8 = 2^m + 7 by omega]

theorem sparse_raw {f : Filling} (hf : Weave.OddCube.Odd f) (m n d : ℕ) :
    (∃ R : Raw.Tree (Address m n), R.depth ≤ d ∧
      ∀ t, few t → (R.run t = true ↔ accepts f (expand t))) ↔ sparseCost m n ≤ d := by
  rw [← fixed_cost]
  constructor
  · rintro ⟨R,le,h⟩
    exact (Sparse.lower R (fun t s => (h t s).trans (small_test hf t s))).trans le
  · intro le
    obtain ⟨R,ok,cost⟩ := Sparse.upper (Witness m) Corner (Corner × Witness n)
    exact ⟨R,cost.trans le,fun t s => (ok t s).trans (small_test hf t s).symm⟩

theorem all_coord (x : Axes m n → Bool) : addr (coordinates x) = x := by
  obtain ⟨r,s,w,eq⟩ := HiddenPanel.all_addresses (x ∘ Sum.inr)
  have split : x = addr (m:=m) (n:=n) (x ∘ Sum.inl,s,r,w) := by
    funext t
    cases t with
    | inl => rfl
    | inr i => exact (congrFun eq i).symm
  rw [split,recover]

/-- Equality to each of at most eight points is a conjunction of
m+n+6 literals on ordinary Boolean addresses. -/
theorem linear_dnf (t : OnlineExtension.Table (Axes m n)) (s : few (t ∘ addr)) :
    ∃ S : Finset (Axes m n → Bool), S.card ≤ 8 ∧
      (∀ x, t x = true ↔ ∃ y ∈ S, ∀ i, x i = y i) ∧
      S.card * Fintype.card (Axes m n) ≤ 8 * (m+n+6) := by
  obtain ⟨h,le,eq⟩ := few_iff.mp s
  have short := (Finset.card_image_le (f:=addr) (s:=h)).trans le
  refine ⟨h.image addr,short,?_,?_⟩
  · intro x
    constructor
    · intro hx
      have z : coordinates x ∈ h := (eq _).mp (by simp [all_coord,hx])
      exact ⟨x,Finset.mem_image.mpr ⟨coordinates x,z,all_coord x⟩,fun _ => rfl⟩
    · rintro ⟨y,mem,same⟩
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp mem
      rw [funext same]
      exact (eq a).mpr ha
  · have count : Fintype.card (Axes m n) = m+n+6 := by
      simp only [Axes,HiddenPanel.Coords,HiddenPanel.Header,Fintype.card_sum,Fintype.card_fin]
      omega
    rw [count]
    exact Nat.mul_le_mul_right _ short

variable {ι : Type*} {K : ι → Type} [∀ i, Field (K i)] [∀ i, Fintype (K i)]
def sparseSolves (f : Filling) (R : ExtensionBound.Tree K (Axes m n)) :=
  ∀ t P, few (t ∘ addr) → OnlineExtension.Extends t P →
    (R.run P = true ↔ accepts f (expand (t ∘ addr)))

theorem sparse_extension (i : ι) {f : Filling} (hf : Weave.OddCube.Odd f) (m n d : ℕ) :
    (∃ R : ExtensionBound.Tree K (Axes m n), R.depth ≤ d ∧ sparseSolves f R) ↔
      sparseCost m n ≤ d := by
  have sim := OnlineExtension.no_gain (K:=K) i (fun t => few (t ∘ addr)) (property m n) d
  constructor
  · rintro ⟨R,le,ok⟩
    obtain ⟨S,depth,read⟩ := sim.mp ⟨R,le,fun t P s v => Bool.eq_iff_iff.mpr
      ((ok t P s v).trans (raw_iff hf _).symm)⟩
    apply (sparse_raw hf m n d).mp
    refine ⟨rename coordinates S,by rwa [rename_depth],fun t h => ?_⟩
    rw [rename_run,read (t ∘ coordinates) h]
    exact raw_iff hf t
  · intro le
    obtain ⟨S,depth,read⟩ := (sparse_raw hf m n d).mpr le
    have ready : ∀ t : OnlineExtension.Table (Axes m n), few (t ∘ addr) →
        (rename addr S).run t = property m n t := by
      intro t h
      rw [rename_run]
      exact Bool.eq_iff_iff.mpr ((read _ h).trans (raw_iff hf _).symm)
    obtain ⟨R,dept,ok⟩ := sim.mpr ⟨_,by rwa [rename_depth],ready⟩
    exact ⟨R,dept,fun t P s v => by rw [ok t P s v,property,raw_iff hf]⟩

theorem sparse_actual (i : ι) {f : Filling} (hf : Weave.OddCube.Odd f)
    (R : ExtensionBound.Tree K (Axes m n)) (ok : sparseSolves f R) :
    ∃ t P, few (t ∘ addr) ∧ OnlineExtension.Extends t P ∧ sparseCost m n ≤ spent R P := by
  by_contra! small
  let d := sparseCost m n - 1
  have bound : sparseCost m n ≤ d := by
    apply (sparse_extension (K:=K) i hf m n d).mp
    refine ⟨stop R d,stop_depth _ _,fun t P s good => ?_⟩
    have short := small t P s good
    rw [stop_run R P d (by unfold d; omega)]
    exact ok t P s good
  have pos : 0 < sparseCost m n := Nat.mul_pos (Nat.succ_pos (2^m+6))
    (Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))
  unfold d at bound
  omega
end
end BarrierRoundTrip.Stack

#print axioms BarrierRoundTrip.Stack.small_test
#print axioms BarrierRoundTrip.Stack.linear_dnf
#print axioms BarrierRoundTrip.Stack.sparse_raw
#print axioms BarrierRoundTrip.Stack.sparse_extension
#print axioms BarrierRoundTrip.Stack.sparse_actual
