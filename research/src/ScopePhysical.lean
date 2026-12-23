import ScopeGeometry

/-! Transfer the homotopies to the project's actual finite cubical realization. Restrictions may be arbitrary sets of the first k labelled coordinates, even non-open or disconnected ones. -/
namespace KnotRoundTrip.Next.Scope
open Complexity Complexity.SAT
open scoped Classical
noncomputable section
open BarrierRoundTrip.Stars (W)
variable {n m i j k : ℕ} {φ ψ : CNF} {u v a : TotalAssignment} {z x : W}

namespace Geo
open Chambers.Geo (Space corner cube unit pick round line along)
open Shore.Apex.Single.Fibre.Top (answers short short_c finite extend)
open scoped ContinuousMap
open unitInterval
variable {p q : Space} {U : Set Space}

def looks (n : ℕ) (U : Set Space) := ∀ p q : Space, (∀ i<n, p i=q i) → (p∈U ↔ q∈U)
def fibre (φ : CNF) (U : Set Space) := cube φ ∩ U
def enough (φ : CNF) (U : Set Space) :=
  ∀ p q : Space, p∈low φ U → (∀ i<Chambers.width φ, p i=q i) → q∈U
theorem enough_if (t : looks n U) (k : live φ → n≤Chambers.width φ) : enough φ U := by
  intro p q h g
  have w := k ⟨_,h.1.2 _ (round p)⟩
  exact (t _ _ (fun i f => g i (f.trans_le w))).mp h.2

def insert (φ : CNF) (U : Set Space) : C(↥(fibre φ U),↥(low φ U)) :=
  ⟨fun p => ⟨p.val,⟨p.2.1.1,fun a u => (p.2.1.2 _ u).2⟩,p.2.2⟩,continuous_subtype_val.subtype_mk _⟩
def restrict (d : enough φ U) : C(↥(low φ U),↥(fibre φ U)) :=
  ⟨fun p => ⟨_,finite p.2.1,d _ _ p.2 (fun _ l => (ite_eq_left l).symm)⟩,
    ((short_c _).comp continuous_subtype_val).subtype_mk _⟩
def compact (d : enough φ U) : ↥(low φ U) ≃ₕ ↥(fibre φ U) where
  toFun := restrict d
  invFun := insert _ _
  left_inv := by
    symm
    have v : Continuous (fun t : I × ↥(low φ U) => t.2.val) :=
      continuous_subtype_val.comp continuous_snd
    refine Flags.sweep (fun t => line t.2.val (short φ t.2.val) t.1)
      (Flags.line_c v ((short_c _).comp v) continuous_fst) ?_
      (fun _ => _root_.Path.source _) (fun _ => _root_.Path.target _)
    intro x
    obtain ⟨a,b⟩ := along x.2.2.1.1 (finite x.2.2.1).1 x.1
    exact ⟨extend x.2.2.1 (fun i t => b i (ite_eq_left t).symm) a,
      d _ _ x.2.2 (fun i t => (b i (ite_eq_left t).symm).symm)⟩
  right_inv := by
    have e : (restrict d).comp (insert _ _)=ContinuousMap.id _ := by
      apply ContinuousMap.ext
      intro p
      apply Subtype.ext
      change short φ p.val=p.val
      funext i
      rw [short];split
      · rfl
      next l => exact (Chambers.Geo.finite_support p.2.1 _ (le_of_not_gt l)).symm
    rw [e]

theorem over_live (n : ℕ) (φ : CNF) : live (raw n φ) → live φ :=
  fun ⟨a,g⟩ => ⟨_,((actual _ _ a).mp g).1⟩
theorem pulled (t : looks n U) : looks (2*n) (read ⁻¹' U) := by
  intro p q g
  exact t (read p) (read q) (fun i e => g _ (by omega))
theorem enabled (h : φ.Is3CNF) (g : live (raw (width φ) φ)) :
    2*width φ≤Chambers.width (raw (width φ) φ) := by
  have y := lower h (spans φ).1 (over_live _ _ g)
  rw [board,Overall.scale] at y
  exact (room _).trans (y.trans (Overall.bound _))

def forward (h : φ.Is3CNF) (t : looks (width φ) U) :
    ↥(fibre (raw (width φ) φ) (read ⁻¹' U)) ≃ₕ ↥(fibre φ U) :=
  ((compact (enough_if (pulled t) (enabled h))).symm.trans
    (retract (width φ) φ U)).trans (compact (enough_if t (fun _ => bound _)))
theorem same_full (g : same φ ψ) : low φ U=low ψ U := by
  ext p
  constructor
  · exact fun h => ⟨⟨h.1.1,fun a u => (g a).symm.trans (h.1.2 _ u)⟩,h.2⟩
  exact fun h => ⟨⟨h.1.1,fun a u => (g a).trans (h.1.2 _ u)⟩,h.2⟩
theorem exchange (g : same φ ψ) (t : looks (width φ) U) :
    Nonempty (↥(fibre φ U) ≃ₕ ↥(fibre ψ U)) := by
  have v : looks (width ψ) U := (semantic_width g) ▸ t
  have a : ↥(low φ U) ≃ₕ ↥(fibre φ U) := compact (enough_if t (fun _ => bound _))
  rw [same_full g] at a
  exact ⟨a.symm.trans (compact (enough_if v (fun _ => bound _)))⟩
theorem both (h : φ.Is3CNF) (t : looks (width φ) U) (d : Bool) :
    Nonempty (↥(fibre (raw (width φ) φ) (read ⁻¹' U)) ≃ₕ ↥(fibre φ U)) ∧
    Nonempty (↥(fibre φ U) ≃ₕ ↥(fibre (reverse d (middle φ)) U)) :=
  ⟨⟨forward h t⟩,exchange (fun a => ((reverses _ _ a).trans (returns h a)).symm) t⟩

end Geo

end
end KnotRoundTrip.Next.Scope
