import Complexitylib.Circuits.Smolensky
import Complexitylib.Circuits.Smolensky.Internal.Parity
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! A rectangular multi-output form of the low-degree obstruction.
Index r rows of n variables by Fin (r*n). The test in each row is
parity. A prediction is allowed to depend on the whole rectangle. -/
namespace KnotRoundTrip.Next.BoxParity
open Complexity Complexity.Smolensky Finset
open scoped Classical
noncomputable section
variable {r n H D : ℕ}

abbrev Point (r n : ℕ) := BitString (r*n)
abbrev Keys (r n : ℕ) := Finset (Fin (r*n))
abbrev Func (r n : ℕ) := Point r n → ZMod 3
def slice (S : Keys r n) (i : Fin r) := univ.filter fun j : Fin n => finProdFinEquiv (i,j)∈S
def pack (s : Fin r → Finset (Fin n)) : Keys r n :=
  univ.filter fun j => (finProdFinEquiv.symm j).2∈s (finProdFinEquiv.symm j).1
def line (x : Point r n) (i : Fin r) (j : Fin n) := x (finProdFinEquiv (i,j))

theorem read (S : Keys r n) (i : Fin r) (j : Fin n) :
    j∈slice S i ↔ finProdFinEquiv (i,j)∈S := by simp [slice]

theorem restore (s : Fin r → Finset (Fin n)) : slice (pack s)=s := by
  funext i
  ext j
  simp only [read,pack,mem_filter,mem_univ,true_and,Equiv.symm_apply_apply]

theorem inverse (S : Keys r n) : pack (slice S)=S := by
  ext k
  obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective k
  simp only [pack,mem_filter,mem_univ,true_and,Equiv.symm_apply_apply,read]

theorem factors (s : Fin r → Finset (Fin n)) (x : Point r n) :
    signMonomial (pack s) x=∏ i, signMonomial (s i) (line x i) := by
  unfold pack signMonomial
  rw [Finset.prod_filter,←Equiv.prod_comp finProdFinEquiv,Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro i _
  simp only [Equiv.symm_apply_apply,line]
  rw [←Finset.prod_filter]
  simp

def valid (H : ℕ) (S : Keys r n) := ∀ i, (slice S i).card≤H
def small (n H : ℕ) := univ.filter fun s : Finset (Fin n) => s.card≤H
def box (r n H : ℕ) := univ.filter fun S : Keys r n => valid H S

theorem capacity (r n H : ℕ) : (box r n H).card≤(small n H).card^r := by
  let f : ↥(box r n H) → Fin r → ↥(small n H) := fun s i =>
    ⟨slice s.1 i,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp s.property).2 i⟩⟩
  have p : Function.Injective f := by
    intro s t e
    apply Subtype.ext
    have v : slice s.val=slice t.val := funext fun i => congrArg Subtype.val (congrFun e i)
    exact (inverse s.val).symm.trans ((congrArg pack v).trans (inverse t.val))
  simpa only [Fintype.card_coe,Fintype.card_fun,Fintype.card_fin] using
    Fintype.card_le_of_injective _ p

theorem inward {S T : Keys r n} (q : S⊆T) (p : valid H T) : valid H S := by
  intro i
  exact (card_le_card (show slice S i⊆slice T i from fun j h =>
    (read _ _ _).mpr (q ((read _ _ _).mp h)))).trans (p i)

theorem expand {S T : Keys r n} (a : valid H S) (b : T.card≤D) :
    valid (H+D) (S∪T) := by
  intro i
  have e : slice (S∪T) i=slice S i∪slice T i := by ext j;simp [read]
  have v : (slice T i).card≤T.card := by
    apply card_le_card_of_injOn (fun j => finProdFinEquiv (i,j))
    · exact fun j h => (read _ _ _).mp h
    exact fun _ _ _ _ h => (Prod.mk.inj (finProdFinEquiv.injective h)).2
  rw [e];exact (card_union_le _ _).trans (Nat.add_le_add (a _) (v.trans b))

end
end KnotRoundTrip.Next.BoxParity
