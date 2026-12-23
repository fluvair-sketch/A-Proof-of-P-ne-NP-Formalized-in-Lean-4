import FibreErase

/-! Zero-extension outside the finite input width is a genuine
deformation retract, even if deleting clauses changes that width. -/
namespace KnotRoundTrip.Next.Shore.Apex.Single.Fibre
open Complexity Complexity.SAT BarrierRoundTrip
open Overall.Expand (family start)
open Overall.Cap (stamp paint continuous_paint lift_corner)
open TapeCuts (skip)
open Chambers (vertex trim)
open Chambers.Geo (Space cube corner line between draw pick round along agree)
open unitInterval
open scoped Classical ContinuousMap
noncomputable section
variable {b : Bool} {d : Slot} {a u v : TotalAssignment} {z w : Bits} {i j n : ℕ}
  {p q r : Space} {U V : Set ℕ} {φ : CNF}

variable {A B : TotalAssignment → Prop} {X : Type} [TopologicalSpace X] {F : X → Space}
open Seam (travel)

namespace Top
variable {x y w : Lit} {d e : Bool} {k : ℕ}

def short (φ : CNF) (p : Space) : Space := fun i => if i<Chambers.width φ then p i else 0
theorem short_c (φ : CNF) : Continuous (short φ) := by
  apply continuous_pi
  intro i
  by_cases h : i<Chambers.width φ
  · simp only [short,ite_eq_left h];exact continuous_apply _
  simp only [short,ite_eq_right h];exact continuous_const

theorem extend (h : p∈answers φ)
    (g : ∀ i<Chambers.width φ, q i=p i) (e : Chambers.Geo.unit q) : q∈answers φ := by
  refine ⟨e,fun a t => ?_⟩
  let b := fun i => if i<Chambers.width φ then a i else pick p i
  have k : corner p b := by
    intro i
    by_cases k : i<Chambers.width φ
    · rw [←g i k,show b i=a i from ite_eq_left k];exact t i
    simpa only [b,ite_eq_right k] using round p i
  refine Eq.trans ?_ (h.2 _ k)
  apply CNF.evalTotal_eq_of_agree_internal
  intro c g l v
  have w : l.var<Chambers.width φ :=
    Nat.lt_succ_of_le (((Clause.var_le_maxVar v).trans (CNF.clause_maxVar_le_maxVar g)).trans
      (CNF.maxVar_le_encode_length _))
  exact (ite_eq_left w).symm

theorem finite (h : p∈answers φ) : short φ p∈cube φ := by
  have u : Chambers.Geo.unit (short φ p) := by
    intro i;unfold short;split
    · exact h.1 i
    exact ⟨le_rfl,zero_le_one⟩
  have t := extend h (fun i h => ite_eq_left h) u
  exact ⟨u,fun a v => ⟨fun i k => (v i).1 (ite_eq_right (not_lt.mpr k)),t.2 a v⟩⟩
def embed (φ : CNF) : C(↥(cube φ),↥(answers φ)) :=
  ⟨fun p => ⟨p.val,p.2.1,fun a v => (p.2.2 _ v).2⟩,continuous_subtype_val.subtype_mk _⟩
def cut (φ : CNF) : C(↥(answers φ),↥(cube φ)) :=
  ⟨fun p => ⟨_,finite p.2⟩,((short_c _).comp continuous_subtype_val).subtype_mk _⟩

def compact (φ : CNF) : ↥(answers φ) ≃ₕ ↥(cube φ) where
  toFun := cut φ
  invFun := embed φ
  left_inv := by
    symm
    have v : Continuous (fun t : I × ↥(answers φ) => t.2.val) :=
      continuous_subtype_val.comp continuous_snd
    refine Flags.sweep (fun t => line t.2.val (short φ t.2.val) t.1)
      (Flags.line_c v ((short_c _).comp v) continuous_fst) ?_
      (fun _ => _root_.Path.source _) (fun _ => _root_.Path.target _)
    intro x
    obtain ⟨a,b⟩ := along x.2.2.1 (finite x.2.2).1 x.1
    exact extend x.2.2 (fun i t => b i (ite_eq_left t).symm) a
  right_inv := by
    have e : (cut φ).comp (embed φ)=ContinuousMap.id _ := by
      apply ContinuousMap.ext
      intro p
      apply Subtype.ext
      change short φ p.val=p.val
      funext i
      rw [short];split
      · rfl
      next l => exact (Chambers.Geo.finite_support p.2 _ (le_of_not_gt l)).symm
    rw [e]

end Top

end
end KnotRoundTrip.Next.Shore.Apex.Single.Fibre
