import OriginOrder
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Analysis.Convex.Star

/-! Geometric realization of the order complex of the indispensable deletions. This is one specified intrinsic model, not the underlying undirected graph or an embedded knot. -/
namespace CoastlineQ.Own.Origin
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next.Coast.Native
open PNPBlueprint.FixedAlternation
open Quant Contest
open NativeJoin (prior Old)
open Backward (Forced layer allowed view closure follows trim)
open scoped Classical
noncomputable section
variable {P : Packet} {A B S : Set Bits} {z r : Bits} {h k t : ℕ}

variable {D : Finset Bits} {X : Bits → ℝ} {y : Bits}

def space (P : Packet) (S : Set Bits) (D : Finset Bits) : Set (Bits → ℝ) :=
  {v | (∀ y, 0≤v y) ∧ (∀ y, v y≠0 → y∈D) ∧ (∑ y ∈ D, v y)=1 ∧
    ∀ y, v y≠0 → ∀ z, v z≠0 → before P S y z ∨ before P S z y}

def apex (z : Bits) (y : Bits) : ℝ := if y=z then 1 else 0

theorem point (P : Packet) (S : Set Bits) (r : z∈D) :
    apex z∈space P S D := by
  refine ⟨fun y => ?_,fun y h => ?_,?_,fun y h v w => ?_⟩
  · unfold apex;split <;> simp
  · by_cases a : y=z
    · rwa [a]
    exact (h (ite_eq_right a)).elim
  · simp [apex,r]
  have e : y=z := Classical.byContradiction (fun n => h (ite_eq_right n))
  have f : v=z := Classical.byContradiction (fun n => w (ite_eq_right n))
  rw [e,f]
  exact Or.inl (self _ _ _)

theorem radial (u : z∈D) (t : ∀ y∈D, before P S y z) :
    StarConvex ℝ (apex z) (space P S D) := by
  intro v w a b p q o
  have l (y : Bits) (h : (a • apex z + b • v) y≠0) : y=z ∨ v y≠0 := by
    by_cases e : y=z
    · exact .inl e
    exact Or.inr fun f => h (by simp [apex,e,f])
  have c := point P S u
  refine ⟨fun y => ?_,fun y h => ?_,?_,fun y h j f => ?_⟩
  · exact add_nonneg (mul_nonneg p (c.1 y)) (mul_nonneg q (w.1 y))
  · rcases l y h with rfl|r
    · exact u
    exact w.2.1 y r
  · simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,
      ←Finset.mul_sum,c.2.2.1,w.2.2.1,mul_one,o]
  rcases l y h with rfl|e <;> rcases l j f with rfl|i
  · exact .inl (self ..)
  · exact .inr (t _ (w.2.1 _ i))
  · exact .inl (t _ (w.2.1 _ e))
  exact w.2.2.2 _ e _ i

theorem collapses (d : bounded P) (a : stable P A) (r : z∈A)
    (u : irred P A {z} D) :
    ContractibleSpace ↥(space P (remove A D) D) := by
  have hit := u.1.2.2 z (Set.mem_singleton z) r
  have f := radial hit (fun _ h => peak d a u h)
  let X := space P (remove A D) D
  let c : X := ⟨apex z,point _ _ hit⟩
  apply (contractible_iff_id_nullhomotopic X).mpr
  refine ⟨c,⟨⟨⟨fun p => ⟨(p.1 : ℝ) • apex z + (1 - (p.1 : ℝ)) • (p.2 : Bits → ℝ),
    f p.2.2 p.1.2.1 (sub_nonneg.mpr p.1.2.2) (add_sub_cancel _ _)⟩,?_⟩,?_,?_⟩⟩⟩
  · fun_prop
  · intro v; simp
  intro v; simp [c]

/-- Even the actual quantitative lower bound is compatible with
    contraction to the very word that the expensive proof excludes. -/
theorem priced {j b : ℕ} {M : TM j} {x : Qualified M} {C : RawCircuit}
    (held : Lock M x t b) (v : Time.ready j M≤length M x) (l : 0<length M x)
    (a : candidate (packet M x) C) (r : fake M x t∈allowed C) :
    ∃ D, irred (packet M x) (allowed C) {fake M x t} D ∧
      (∀ E, cuts (packet M x) (allowed C) {fake M x t} E → D.card≤E.card) ∧
      b<49152*(size (length M x) C D.card)^2 ∧
      ContractibleSpace ↥(space (packet M x) (remove (allowed C) D) D) := by
  have q : ∀ z∈({fake M x t} : Set Bits), active (packet M x) z ∧ z∉minimum (packet M x) := by
    intro z e
    rw [Set.mem_singleton_iff.mp e]
    exact ⟨target M x v held.time.2,absent M x v held.time.2⟩
  obtain ⟨D,h,m⟩ := minimal (law a) q
  have k := economical h m
  exact ⟨D,k,m,locked_bound held l a h,collapses (safe (Own.legal M x).2) (law a) r k⟩

end
end CoastlineQ.Own.Origin
