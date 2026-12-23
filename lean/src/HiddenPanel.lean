import ExtensionBound
import LocalNatural
import ProjectedDensity
import Mathlib.Data.Fintype.Sum

/-!
Two families of eight-row panels. Each row has a unique live slot with a
unique witness. Changing the slot in the first row changes the answer to
the Cauchy test. All rows share a single unknown witness of length n.

The query bound concerns evaluation access to a worst-case extension,
without a description of the hidden witness or the panel's defining circuit.
-/
namespace BarrierRoundTrip.HiddenPanel
open BarrierRoundTrip.ExtensionBound (Probe Spike vertex indicator indicator_value
  indicator_degree hidden_word)
open Weave.OddCube (Corner Filling origin)
open ProjectedDensity (Table Witness project)
open MvPolynomial Finset
open scoped Classical
noncomputable section

variable {n : ℕ}

def route (b : Bool) (r : Corner) : Corner :=
  if b then r else if r = origin then (false,false,true) else r

def panel (b : Bool) (a : Witness n) : Table n :=
  fun r s w => decide (s = route b r ∧ w = a)

theorem unique (b : Bool) (a : Witness n) (r s : Corner) (w : Witness n) :
    panel b a r s w = true ↔ s = route b r ∧ w = a :=
  decide_eq_true_iff

theorem projected (b : Bool) (a : Witness n) :
    project (panel b a) = fun r s => decide (s = route b r) := by
  funext r s
  apply Bool.eq_iff_iff.mpr
  simp only [project,decide_eq_true_eq,unique]
  exact ⟨fun ⟨_,h,_⟩ => h,fun h => ⟨a,h,rfl⟩⟩

/-- For b=false the first column is empty, while the second column
has two live slots. For b=true the projected matrix is the identity. -/
theorem outcome {f : Filling} (hf : Weave.OddCube.Odd f) (b : Bool) (a : Witness n) :
    LocalNatural.total f (project (panel b a)) = 1 ↔ b = true := by
  rw [projected, LocalNatural.accept_iff hf]
  unfold Weave.OddCube.Odd
  cases b <;> decide

/-- The upper bound on this promise only probes one fixed cell. -/
theorem read_one_cell (b : Bool) (a : Witness n) :
    (∃ w, panel b a origin origin w = true) ↔ b = true := by
  have e : origin = route b origin ↔ b = true := by cases b <;> decide
  simp only [unique,e]
  exact ⟨fun ⟨_,h,_⟩ => h,fun h => ⟨a,h,rfl⟩⟩

abbrev Header := Fin 3 ⊕ Fin 3
abbrev Coords (n : ℕ) := Header ⊕ Fin n

def bits (r : Corner) : Fin 3 → Bool
  | 0 => r.1
  | 1 => r.2.1
  | 2 => r.2.2

def unpack (x : Fin 3 → Bool) : Corner := (x 0,x 1,x 2)

theorem bits_unpack (x : Fin 3 → Bool) : bits (unpack x) = x := by
  funext i
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;> rfl

def header (r s : Corner) : Header → Bool := Sum.elim (bits r) (bits s)

theorem header_eq (r s i j : Corner) : header r s = header i j ↔ r=i ∧ s=j := by
  constructor
  · intro h
    exact ⟨congrArg (fun f => unpack (f ∘ Sum.inl)) h,
      congrArg (fun f => unpack (f ∘ Sum.inr)) h⟩
  · rintro ⟨rfl,rfl⟩; rfl

def address (r s : Corner) (w : Witness n) : Coords n → Bool :=
  Sum.elim (header r s) w

/-- These are all the Boolean inputs in dimension n+6. -/
theorem all_addresses (x : Coords n → Bool) : ∃ r s w, address r s w = x := by
  let u := x ∘ Sum.inl
  refine ⟨unpack (u ∘ Sum.inl),unpack (u ∘ Sum.inr),x ∘ Sum.inr,?_⟩
  unfold address header
  rw [bits_unpack,bits_unpack]
  funext v; rcases v with (i|j)|t <;> rfl

section SingleField
variable {K : Type} [Field K]

def routePoly (b : Bool) : MvPolynomial Header K :=
  ∑ i : Corner, indicator (header i (route b i))

theorem route_value (b : Bool) (r s : Corner) :
    eval (vertex (header r s)) (routePoly b : MvPolynomial Header K) =
      if s=route b r then 1 else 0 := by
  rw [routePoly,map_sum,sum_eq_single r]
  · simp [indicator_value,header_eq]
  · intro i _ ne
    simp [indicator_value,header_eq,Ne.symm ne]
  · simp

theorem route_degree (b : Bool) (i : Header) :
    degreeOf i (routePoly b : MvPolynomial Header K) ≤ 1 := by
  apply (degreeOf_sum_le i _ _).trans
  exact Finset.sup_le fun _ _ => indicator_degree _ i

private theorem off_degree {σ τ : Type} {g : σ → τ} (p : MvPolynomial σ K)
    (inj : Function.Injective g) (j : τ) (off : ∀ i, g i ≠ j) :
    degreeOf j (rename g p) = 0 := by
  rw [degreeOf_def,degrees_rename_of_injective inj]
  apply Multiset.count_eq_zero_of_notMem
  intro h
  obtain ⟨i,_,e⟩ := Multiset.mem_map.mp h
  exact off i e

def lift (b : Bool) (P : MvPolynomial (Fin n) K) : MvPolynomial (Coords n) K :=
  rename Sum.inl (routePoly b) * rename Sum.inr P

theorem lift_eval (b : Bool) (P : MvPolynomial (Fin n) K) (y : Coords n → K) :
    eval y (lift b P) =
      eval (y ∘ Sum.inl) (routePoly b) * eval (y ∘ Sum.inr) P := by
  rw [lift,map_mul,eval_rename,eval_rename]

def Extends (T : Table n) (P : MvPolynomial (Coords n) K) : Prop :=
  (∀ j, degreeOf j P ≤ 2) ∧
    ∀ r s w, eval (vertex (address r s w)) P = if T r s w then 1 else 0

/-- Disjoint sets of variables preserve the individual degree bound. -/
theorem lift_extends (b : Bool) {a : Witness n} {P : MvPolynomial (Fin n) K}
    (h : Spike a P) : Extends (panel b a) (lift b P) := by
  have hl : Function.Injective (Sum.inl : Header → Coords n) :=
    fun _ _ e => Sum.inl.inj e
  have hr : Function.Injective (Sum.inr : Fin n → Coords n) :=
    fun _ _ e => Sum.inr.inj e
  constructor
  · intro j
    apply (degreeOf_mul_le _ _ _).trans
    cases j with
    | inl i =>
      rw [degreeOf_rename_of_injective hl,off_degree _ hr _ (by simp),Nat.add_zero]
      exact (route_degree _ _).trans (by decide)
    | inr i =>
      rw [degreeOf_rename_of_injective hr,off_degree _ hl _ (by simp),Nat.zero_add]
      exact h.1 _
  · intro r s w
    rw [lift_eval]
    change eval (vertex (header r s)) (routePoly b) * eval (vertex w) P = _
    rw [route_value,h.2]
    by_cases e : s = route b r <;> simp [panel,e]

end SingleField

variable {ι : Type*} {K : ι → Type} [∀ i, Field (K i)] [∀ i, Fintype (K i)]

def tail (x : Probe K (Coords n)) : Probe K (Fin n) := ⟨x.1,x.2 ∘ Sum.inr⟩

/-- The same hidden a works for both possible answers and for every field,
even if the probes assign non-Boolean coordinates to the row and column. -/
theorem hidden_panel (Q : Finset (Probe K (Coords n))) (small : Q.card < 2^n) :
    ∃ (a : Witness n) (H : Bool → ∀ i, MvPolynomial (Coords n) (K i)),
      (∀ b i, Extends (panel b a) (H b i)) ∧
      ∀ b, ∀ x ∈ Q, eval x.2 (H b x.1) = 0 := by
  obtain ⟨a,P,spike,silent⟩ := hidden_word (Q.image tail)
    (lt_of_le_of_lt card_image_le small)
  refine ⟨a,fun b i => lift b (P i),fun b i => lift_extends b (spike i),?_⟩
  intro b x mem
  have zero : eval (x.2 ∘ Sum.inr) (P x.1) = 0 :=
    silent (tail x) (mem_image_of_mem _ mem)
  rw [lift_eval,zero,mul_zero]

end
end BarrierRoundTrip.HiddenPanel

#print axioms BarrierRoundTrip.HiddenPanel.outcome
#print axioms BarrierRoundTrip.HiddenPanel.read_one_cell
#print axioms BarrierRoundTrip.HiddenPanel.all_addresses
#print axioms BarrierRoundTrip.HiddenPanel.lift_extends
#print axioms BarrierRoundTrip.HiddenPanel.hidden_panel
